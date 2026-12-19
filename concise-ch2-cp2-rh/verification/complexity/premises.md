# Complexity proof inventory

The replay covers 193 local theorems and 0 other local declarations. Local names omit `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.`. Ancestor namespaces use their last component.

Each path follows direct references in types and proof terms from the nearest root. A path establishes reachability. To see which premises remain, read the complete root statements, including implications inside the conclusions. Lean checks the arguments supplied at each application during replay.

Binder numbers follow the outer quantifiers and arrows in order. Bold names mark proposition premises. The audit lists references present only in the proof separately from statement references, which may also occur in the proof.

## Datum entry `complexity_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. **`given`** (`And`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Concise.ContactInput.observe`, `Profile.Bridge`, `branch_additive`, `branch_agree`, `branch_alternatives`, `branch_axis`, `branch_binary`, `branch_binary_entry`, `branch_bottom`, `branch_build`, `branch_calibration`, `branch_cell`, `branch_common`, `branch_compare`, `branch_compatible`, `branch_composition`, `branch_consensus`, `branch_context`, `branch_context_count`, `branch_cross_product`, `branch_crossing`, `branch_cutoff`, `branch_decision`, `branch_descent`, `branch_diagonal_product`, `branch_different`, `branch_direct_return`, `branch_displacement`, `branch_distinguish`, `branch_edge`, `branch_edge_depth`, `branch_edge_measure`, `branch_erasure`, `branch_exact_return`, `branch_examples`, `branch_exchange`, `branch_exchange_test`, `branch_extract`, `branch_faces`, `branch_factor`, `branch_factor_test`, `branch_faithful`, `branch_fold`, `branch_fold_sound`, `branch_front`, `branch_growth`, `branch_identify`, `branch_interface`, `branch_involution`, `branch_leaf`, `branch_leaf_test`, `branch_level`, `branch_magnitude`, `branch_magnitude_product`, `branch_match`, `branch_minimal`, `branch_mirror`, `branch_occurs`, `branch_paired_reading`, `branch_period`, `branch_positive_unique`, `branch_project`, `branch_read_power`, `branch_reciprocal`, `branch_reflection`, `branch_relative`, `branch_relative_join`, `branch_reproduce`, `branch_reverse_scale`, `branch_route`, `branch_separation`, `branch_subtree`, `branch_successor`, `branch_support`, `branch_switch`, `branch_test_pair`, `branch_through`, `branch_transitive`, `branch_transport`, `branch_turn`, `branch_two_coordinates`, `branch_two_questions`, `branch_unit`, `branch_unit_return`, `branch_unit_scale`, `branch_visible_entry`, `branch_weight`, `branch_witness`, `polar_select`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.ah_coordinates`, `Joint.au_criterion`, `Joint.au_fixed`, `Joint.au_solution`, `Joint.hs_common_unit`, `Joint.hs_dual`, `Joint.hs_face_order`, `Joint.hs_member_rule`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rax_solution_iff`, `Joint.rgc_eval`, `Joint.rgc_partner`, `Joint.rw_grid`, `Joint.rw_marked`, `Joint.rw_step`, `Joint.sx_quiet`, `Contact.Agree`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `ActiveLink`, `ReadThrough`, `SameViews`, `Joint.ac_recip`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.hs_member`, `Joint.hs_unit`, `Joint.rax_solution`, `Joint.rc_count`, `Joint.ro_less`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.rpow_at`, `State.Links`, `Profile.TableSelected`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`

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
                                    (have root := fun R T =>
                                        SameViews
                                            Q T ∧
                                          ∀ (i j : X),
                                            ReadThrough
                                                Q T T i j ↔
                                              R i j;
                                      (∀ (R : X → X → Prop),
                                          SameViews
                                              Q R →
                                            (∃ S T,
                                                root R S ∧
                                                  root R T ∧
                                                    (¬∀ (i j : X), S i j ↔ T i j) ∧
                                                      ∀ (U : X → X → Prop),
                                                        root R U →
                                                          (∀ (i j : X), S i j ↔ U i j) ∨
                                                            ∀ (i j : X), T i j ↔ U i j) ∧
                                              ∀ (S T : X → X → Prop),
                                                root R S →
                                                  root R T →
                                                    ((∀ (i j : X),
                                                          ReadThrough
                                                              Q S T i j ↔
                                                            R i j) ↔
                                                        ∀ (i j : X), S i j ↔ T i j) ∧
                                                      ((∀ (i j : X),
                                                          ReadThrough
                                                              Q S T i j ↔
                                                            ReadThrough
                                                              Q R
                                                              (State.Links
                                                                K)
                                                              i j) ↔
                                                        ¬∀ (i j : X), S i j ↔ T i j)) ∧
                                        ¬∃ F,
                                            (∀ (R : X → X → Prop),
                                                SameViews
                                                    Q R →
                                                  root R (F R)) ∧
                                              ∀ (R S T : X → X → Prop),
                                                SameViews
                                                    Q R →
                                                  SameViews
                                                      Q S →
                                                    SameViews
                                                        Q T →
                                                      (∀ (i j : X),
                                                          ReadThrough
                                                              Q R S i j ↔
                                                            T i j) →
                                                        ∀ (i j : X),
                                                          ReadThrough
                                                              Q (F R) (F S) i j ↔
                                                            F T i j) ∧
                                      (∃ t,
                                          Profile.IntrinsicSum Q e e
                                              t ∧
                                            have stage := fun d x T =>
                                              SameViews
                                                  Q T ∧
                                                ∃ a,
                                                  (∀ (i : X), T e i ↔ Q a i) ∧
                                                    Joint.rpow_at
                                                      Q e o a d x;
                                            have returns := fun x T =>
                                              (SameViews
                                                    Q T ∨
                                                  ∀ (i j : X), ¬T i j) ∧
                                                ∀ (S : X → X → Prop),
                                                  SameViews
                                                      Q S →
                                                    ∀ (i : X),
                                                      Contact.A Q e i →
                                                        (S x i ↔
                                                          ReadThrough
                                                            Q T
                                                            (ReadThrough
                                                              Q S T)
                                                            e i);
                                            (∀ (x : X) (T : X → X → Prop),
                                                stage e x T ↔
                                                  SameViews
                                                      Q T ∧
                                                    ∀ (i : X), T e i ↔ Q x i) ∧
                                              (∀ (x : X),
                                                  Contact.A Q e x →
                                                    ¬Concise.NativeIncidencePlane.Origin Q x →
                                                      ∀ (T : X → X → Prop), stage t x T ↔ returns x T) ∧
                                                (∀ (d m : X),
                                                    Joint.rc_count
                                                        Q e o d →
                                                      Profile.IntrinsicSum
                                                          Q d d m →
                                                        ∀ (x : X) (T : X → X → Prop),
                                                          stage m x T ↔
                                                            SameViews
                                                                Q T ∧
                                                              stage d x
                                                                (ReadThrough
                                                                  Q T T)) ∧
                                                  (∀ (d m : X),
                                                      Joint.rc_count
                                                          Q e o d →
                                                        Profile.IntrinsicSum
                                                            Q d d m →
                                                          ∀ (x : X) (R : X → X → Prop),
                                                            stage d x R ↔
                                                              ∃ T,
                                                                stage m x T ∧
                                                                  ∀ (i j : X),
                                                                    ReadThrough
                                                                        Q T T i j ↔
                                                                      R i j) ∧
                                                    Joint.rc_count
                                                        Q e o o ∧
                                                      ∀ (n : X),
                                                        Joint.rc_count
                                                            Q e o n →
                                                          ∃ d,
                                                            Joint.rpow_at
                                                                Q e o t n d ∧
                                                              Joint.rc_count
                                                                  Q e o d ∧
                                                                ¬LocalBook.SameRow
                                                                      Q d o ∧
                                                                  (∀ (m : X),
                                                                      Joint.rpow_at
                                                                          Q e o t n m →
                                                                        LocalBook.SameRow
                                                                          Q m d) ∧
                                                                    (∃ j m,
                                                                        Profile.IntrinsicSum
                                                                            Q n e j ∧
                                                                          Joint.rc_count
                                                                              Q e o j ∧
                                                                            Joint.ro_less
                                                                                Q e o n j ∧
                                                                              Joint.rpow_at
                                                                                  Q e o t j m ∧
                                                                                Profile.IntrinsicSum
                                                                                    Q d d m ∧
                                                                                  Joint.ro_less
                                                                                    Q e o d m) ∧
                                                                      (∀ (a b x y p q u v : X),
                                                                          OrbitPlane.Aligned
                                                                              Q e a →
                                                                            OrbitPlane.Aligned
                                                                                Q e b →
                                                                              Joint.rpow_at
                                                                                  Q e o a d x →
                                                                                Joint.rpow_at
                                                                                    Q e o b d y →
                                                                                  Joint.ap_value
                                                                                      Q e o a a p →
                                                                                    Joint.ap_value
                                                                                        Q e o b b q →
                                                                                      Joint.ap_value
                                                                                          Q e o x x u →
                                                                                        Joint.ap_value
                                                                                            Q e o y y v →
                                                                                          (LocalBook.SameRow
                                                                                              Q p q ↔
                                                                                            LocalBook.SameRow
                                                                                              Q u v)) ∧
                                                                        (∀ (a x : X),
                                                                            OrbitPlane.Aligned
                                                                                Q e a →
                                                                              Joint.rpow_at
                                                                                  Q e o a d x →
                                                                                (Q a a ↔ Q x x)) ∧
                                                                          ∀ (x : X),
                                                                            Contact.A Q e x →
                                                                              ¬Concise.NativeIncidencePlane.Origin
                                                                                    Q x →
                                                                                (∃ T, stage d x T) ∧
                                                                                  ∃ I,
                                                                                    (∀ (i : X),
                                                                                        Joint.rc_count
                                                                                            Q e o i →
                                                                                          Joint.ro_less
                                                                                              Q e o i d →
                                                                                            ∃ T, I i T) ∧
                                                                                      (∀ (T : X → X → Prop),
                                                                                          stage d x T ↔
                                                                                            ∃ i, I i T) ∧
                                                                                        ∀ (i : X)
                                                                                          (T : X → X → Prop),
                                                                                          I i T →
                                                                                            Joint.rc_count
                                                                                                Q e o i ∧
                                                                                              Joint.ro_less
                                                                                                  Q e o i d ∧
                                                                                                ∀ (j : X)
                                                                                                  (U :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  I j U →
                                                                                                    (LocalBook.SameRow
                                                                                                        Q i
                                                                                                        j ↔
                                                                                                      ∀
                                                                                                        (s t :
                                                                                                          X),
                                                                                                        T s
                                                                                                            t ↔
                                                                                                          U s
                                                                                                            t)) ∧
                                        (have J := fun x u =>
                                            ∃ a b c d r s,
                                              Joint.am_star
                                                  Q e o a c ∧
                                                Joint.am_star
                                                    Q e o b d ∧
                                                  Joint.am_mul
                                                      Q e o b f r ∧
                                                    Profile.IntrinsicSum
                                                        Q a r x ∧
                                                      Joint.am_mul
                                                          Q e o d f s ∧
                                                        Profile.IntrinsicSum
                                                          Q c s u;
                                          J e e ∧
                                            J o o ∧
                                              J f f ∧
                                                (∀ (x : X), ∃ u, J x u) ∧
                                                  (∀ (x u : X), J x u → J u x) ∧
                                                    (∀ (a : X),
                                                        OrbitPlane.Aligned
                                                            Q e a →
                                                          ∀ (b : X),
                                                            J a b ↔
                                                              Joint.am_star
                                                                Q e o a b) ∧
                                                      ∀ (x y u v : X),
                                                        J x u →
                                                          J y v →
                                                            (LocalBook.SameRow
                                                                  Q x y ↔
                                                                LocalBook.SameRow
                                                                  Q u v) ∧
                                                              (Q x y ↔ Q u v) ∧
                                                                (∀ (z : X), K x y z ↔ K v u z) ∧
                                                                  (∀ (z : X), L x y z ↔ L v u z) ∧
                                                                    ∀ (R : X → X → Prop),
                                                                      SameViews
                                                                          Q R →
                                                                        (R x y ↔ R v u)) ∧
                                          (have stage := fun d x T =>
                                              SameViews
                                                  Q T ∧
                                                ∃ a,
                                                  (∀ (i : X), T e i ↔ Q a i) ∧
                                                    Joint.rpow_at
                                                      Q e o a d x;
                                            have root := fun R T =>
                                              SameViews
                                                  Q T ∧
                                                ∀ (i j : X),
                                                  ReadThrough
                                                      Q T T i j ↔
                                                    R i j;
                                            have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                                            have hit := fun T => ∃ z, T z z;
                                            have closed := fun C =>
                                              ∀ (R : X → X → Prop),
                                                C R →
                                                  SameViews
                                                      Q R ∧
                                                    fixed R ∧ ∃ T, C T ∧ root R T;
                                            have Dg := fun R =>
                                              SameViews
                                                  Q R ∧
                                                hit R;
                                            have separates := fun R =>
                                              ∃ A,
                                                (∀ (T U : X → X → Prop),
                                                    (∀ (i j : X), T i j ↔ U j i) → (A T ↔ A U)) ∧
                                                  ∃ T,
                                                    root R T ∧
                                                      A T ∧
                                                        ∀ (U : X → X → Prop),
                                                          root R U → A U → ∀ (i j : X), T i j ↔ U i j;
                                            ((∀ (d x : X) (T : X → X → Prop),
                                                  stage d x T →
                                                    ∀ (y : X),
                                                      (stage d y fun i j => T j i) ↔
                                                        Joint.am_star
                                                          Q e o x y) ∧
                                                ∀ (R : X → X → Prop),
                                                  SameViews
                                                      Q R →
                                                    ∃ x,
                                                      (∀ (i : X), R e i ↔ Q x i) ∧
                                                        (fixed R ↔
                                                            Joint.am_star
                                                              Q e o x x) ∧
                                                          (hit R ↔
                                                              Joint.ro_real_square
                                                                Q e o x) ∧
                                                            ∀ (t : X),
                                                              Profile.IntrinsicSum
                                                                  Q e e t →
                                                                ∀ (n : X),
                                                                  Joint.rc_count
                                                                      Q e o n →
                                                                    ∃ j m,
                                                                      Profile.IntrinsicSum
                                                                          Q n e j ∧
                                                                        Joint.rpow_at
                                                                            Q e o t j m ∧
                                                                          (∃ T, stage m x T) ∧
                                                                            (∀ (T : X → X → Prop),
                                                                                stage m x T →
                                                                                  ((stage m x fun i k =>
                                                                                      T k i) ↔
                                                                                    fixed R)) ∧
                                                                              ((∃ T, stage m x T ∧ fixed T) ↔
                                                                                  hit R) ∧
                                                                                (fixed R →
                                                                                    ((∃ A,
                                                                                        (∀
                                                                                            (T U :
                                                                                              X → X → Prop),
                                                                                            (∀ (i k : X),
                                                                                                T i k ↔
                                                                                                  U k i) →
                                                                                              (A T ↔ A U)) ∧
                                                                                          ∃ T,
                                                                                            stage m x T ∧
                                                                                              A T ∧
                                                                                                ∀
                                                                                                  (U :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  stage m x
                                                                                                      U →
                                                                                                    A U →
                                                                                                      ∀
                                                                                                        (i k :
                                                                                                          X),
                                                                                                        T i
                                                                                                            k ↔
                                                                                                          U i
                                                                                                            k) ↔
                                                                                      hit R)) ∧
                                                                                  (hit R →
                                                                                    ∃ S T,
                                                                                      stage m x S ∧
                                                                                        stage m x T ∧
                                                                                          fixed S ∧
                                                                                            fixed T ∧
                                                                                              hit S ∧
                                                                                                ¬hit T ∧
                                                                                                  (¬∀
                                                                                                        (i j :
                                                                                                          X),
                                                                                                        S i
                                                                                                            j ↔
                                                                                                          T i
                                                                                                            j) ∧
                                                                                                    ∀
                                                                                                      (V :
                                                                                                        X →
                                                                                                          X →
                                                                                                            Prop),
                                                                                                      stage m
                                                                                                          x
                                                                                                          V →
                                                                                                        (fixed
                                                                                                              V ↔
                                                                                                            (∀
                                                                                                                (i
                                                                                                                  j :
                                                                                                                  X),
                                                                                                                S
                                                                                                                    i
                                                                                                                    j ↔
                                                                                                                  V
                                                                                                                    i
                                                                                                                    j) ∨
                                                                                                              ∀
                                                                                                                (i
                                                                                                                  j :
                                                                                                                  X),
                                                                                                                T
                                                                                                                    i
                                                                                                                    j ↔
                                                                                                                  V
                                                                                                                    i
                                                                                                                    j) ∧
                                                                                                          (hit
                                                                                                              V ↔
                                                                                                            ∀
                                                                                                              (i
                                                                                                                j :
                                                                                                                X),
                                                                                                              S
                                                                                                                  i
                                                                                                                  j ↔
                                                                                                                V
                                                                                                                  i
                                                                                                                  j))) ∧
                                              (Dg Q ∧
                                                  closed Dg ∧
                                                    (∀ (R : X → X → Prop), Dg R ↔ ∃ C, closed C ∧ C R) ∧
                                                      (∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            ∀ (T : X → X → Prop),
                                                              root R T → (fixed T ↔ hit R)) ∧
                                                        ∀ (R : X → X → Prop),
                                                          Dg R →
                                                            ∃ T,
                                                              Dg T ∧
                                                                root R T ∧
                                                                  (∀ (U : X → X → Prop),
                                                                      root R U →
                                                                        (hit U ↔
                                                                          ∀ (i j : X), T i j ↔ U i j)) ∧
                                                                    ∀ (C : (X → X → Prop) → Prop),
                                                                      closed C →
                                                                        C R →
                                                                          ∃ U,
                                                                            C U ∧
                                                                              root R U ∧
                                                                                ∀ (i j : X), T i j ↔ U i j) ∧
                                                (∀ (t : X),
                                                    Profile.IntrinsicSum
                                                        Q e e t →
                                                      ∀ (R : X → X → Prop),
                                                        Dg R →
                                                          ∃ x,
                                                            (∀ (i : X), R e i ↔ Q x i) ∧
                                                              have reached := fun T =>
                                                                hit T ∧
                                                                  ∃ n d,
                                                                    Joint.rpow_at
                                                                        Q e o t n d ∧
                                                                      stage d x T;
                                                              reached R ∧
                                                                closed reached ∧
                                                                  (∀ (n : X),
                                                                      Joint.rc_count
                                                                          Q e o n →
                                                                        ∃ d T,
                                                                          Joint.rpow_at
                                                                              Q e o t n d ∧
                                                                            reached T ∧
                                                                              stage d x T ∧
                                                                                ∀ (U : X → X → Prop),
                                                                                  stage d x U →
                                                                                    (hit U ↔
                                                                                      ∀ (i j : X),
                                                                                        T i j ↔ U i j)) ∧
                                                                    ∀ (C : (X → X → Prop) → Prop),
                                                                      closed C →
                                                                        C R →
                                                                          ∀ (T : X → X → Prop),
                                                                            reached T →
                                                                              ∃ U,
                                                                                C U ∧
                                                                                  ∀ (i j : X),
                                                                                    T i j ↔ U i j) ∧
                                                  (∀ (R S : X → X → Prop),
                                                      Dg R →
                                                        Dg S →
                                                          Dg
                                                              (ReadThrough
                                                                Q R S) ∧
                                                            ∀ (A B : X → X → Prop),
                                                              root R A →
                                                                root S B →
                                                                  hit A →
                                                                    hit B →
                                                                      Dg
                                                                          (ReadThrough
                                                                            Q A B) ∧
                                                                        root
                                                                            (ReadThrough
                                                                              Q R S)
                                                                            (ReadThrough
                                                                              Q A B) ∧
                                                                          ∀ (U : X → X → Prop),
                                                                            root
                                                                                (ReadThrough
                                                                                  Q R S)
                                                                                U →
                                                                              (hit U ↔
                                                                                ∀ (i j : X),
                                                                                  ReadThrough
                                                                                      Q A B i j ↔
                                                                                    U i j)) ∧
                                                    (∀ (R : X → X → Prop),
                                                        SameViews
                                                            Q R →
                                                          fixed R →
                                                            (separates R ↔ hit R) ∧
                                                              ∀ (T : X → X → Prop),
                                                                root R T →
                                                                  (root R fun i j => T j i) ∧
                                                                    (fixed T ↔ hit R)) ∧
                                                      fixed
                                                          (State.Links
                                                            L) ∧
                                                        hit
                                                            (State.Links
                                                              L) ∧
                                                          separates
                                                              (State.Links
                                                                L) ∧
                                                            fixed
                                                                (State.Links
                                                                  K) ∧
                                                              ¬hit
                                                                    (State.Links
                                                                      K) ∧
                                                                ¬separates
                                                                      (State.Links
                                                                        K) ∧
                                                                  (∃ T,
                                                                      root
                                                                        (State.Links
                                                                          K)
                                                                        T) ∧
                                                                    (∀ (T : X → X → Prop),
                                                                        SameViews
                                                                            Q T →
                                                                          have H := fun x y =>
                                                                            ∀ (i : X), T x i ↔ Q y i;
                                                                          (root
                                                                                (State.Links
                                                                                  K)
                                                                                T ↔
                                                                              Profile.TableSelected
                                                                                K H) ∧
                                                                            (root
                                                                                (State.Links
                                                                                  K)
                                                                                T ↔
                                                                              Profile.TableSelected
                                                                                L H)) ∧
                                                                      ∀ (T : X → X → Prop),
                                                                        root
                                                                            (State.Links
                                                                              K)
                                                                            T →
                                                                          (root
                                                                              (State.Links
                                                                                K)
                                                                              fun i j => T j i) ∧
                                                                            (∃ i, T e i ∧ ¬T i e) ∧
                                                                              ∀ (U : X → X → Prop),
                                                                                root
                                                                                    (State.Links
                                                                                      K)
                                                                                    U →
                                                                                  (∀ (i j : X),
                                                                                      T i j ↔ U i j) ∨
                                                                                    ∀ (i j : X),
                                                                                      T j i ↔ U i j) ∧
                                            (have root := fun R T =>
                                                SameViews
                                                    Q T ∧
                                                  ∀ (i j : X),
                                                    ReadThrough
                                                        Q T T i j ↔
                                                      R i j;
                                              have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                                              have hit := fun T => ∃ z, T z z;
                                              have good := fun U => fixed U → hit U;
                                              have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
                                              have compute := fun i x a =>
                                                ∃ b r y,
                                                  Joint.ap_value
                                                      Q e o x x b ∧
                                                    Joint.ro_positive
                                                        Q e o r ∧
                                                      Joint.am_mul
                                                          Q e o r r b ∧
                                                        Profile.IntrinsicSum
                                                            Q x r y ∧
                                                          ((LocalBook.SameRow Q
                                                                y o ∧
                                                              ∃ s,
                                                                Joint.ro_positive
                                                                    Q e o s ∧
                                                                  Joint.am_mul
                                                                      Q e o s s r ∧
                                                                    Joint.am_mul
                                                                      Q e o i s a) ∨
                                                            ¬LocalBook.SameRow
                                                                  Q y o ∧
                                                              ∃ z p d,
                                                                Joint.am_star
                                                                    Q e o y z ∧
                                                                  Profile.IntrinsicSum
                                                                      Q y z p ∧
                                                                    Joint.ro_positive
                                                                        Q e o d ∧
                                                                      Joint.am_mul
                                                                          Q e o d d p ∧
                                                                        Joint.am_mul
                                                                          Q e o a d y);
                                              have run := fun i R u v =>
                                                ∃ x a z,
                                                  row R x ∧
                                                    compute i x a ∧
                                                      Joint.am_mul
                                                          Q e o a u z ∧
                                                        Q z v;
                                              have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
                                              have next := run o;
                                              have safe := fun R =>
                                                SameViews
                                                    Q R ∧
                                                  good R;
                                              have stage := fun d x T =>
                                                SameViews
                                                    Q T ∧
                                                  ∃ a,
                                                    row T a ∧
                                                      Joint.rpow_at
                                                        Q e o a d x;
                                              have trace := fun F n =>
                                                ∀ (R : X → X → Prop) (C : X → (X → X → Prop) → Prop),
                                                  (∀ (j : X),
                                                      LocalBook.SameRow Q j o →
                                                        C j R) →
                                                    (∀ (j k : X) (U : X → X → Prop),
                                                        Joint.rc_count
                                                            Q e o j →
                                                          Profile.IntrinsicSum
                                                              Q j e k →
                                                            C j U → C k (next U)) →
                                                      C n (F R);
                                              (∀ (R T : X → X → Prop),
                                                  SameViews
                                                      Q R →
                                                    root R T →
                                                      ∀ (x a : X),
                                                        row R x →
                                                          row T a →
                                                            ∀ (b r y : X),
                                                              Joint.ap_value
                                                                  Q e o x x b →
                                                                Joint.ro_positive
                                                                    Q e o r →
                                                                  Joint.am_mul
                                                                      Q e o r r b →
                                                                    Profile.IntrinsicSum
                                                                        Q x r y →
                                                                      Joint.ap_value
                                                                          Q e o a a r ∧
                                                                        (¬LocalBook.SameRow
                                                                                Q y o ↔
                                                                            good R) ∧
                                                                          ∀ (z p : X),
                                                                            Joint.am_star
                                                                                Q e o y z →
                                                                              Profile.IntrinsicSum
                                                                                  Q y z p →
                                                                                (∃ q,
                                                                                    Joint.am_mul
                                                                                        Q e o y y q ∧
                                                                                      Joint.am_mul
                                                                                        Q e o x p q) ∧
                                                                                  (∃ c,
                                                                                      Joint.ap_value
                                                                                          Q e o y y c ∧
                                                                                        Joint.am_mul
                                                                                          Q e o p r c) ∧
                                                                                    (¬LocalBook.SameRow
                                                                                          Q y o →
                                                                                      Joint.ro_positive
                                                                                        Q e o p)) ∧
                                                ((∀ (x : X),
                                                      Joint.ro_positive
                                                          Q e o x ↔
                                                        ∃ R,
                                                          SameViews
                                                              Q R ∧
                                                            hit R ∧ row R x) ∧
                                                    ∀ (x a : X),
                                                      Joint.ro_positive
                                                            Q e o a ∧
                                                          Joint.am_mul
                                                            Q e o a a x ↔
                                                        ∃ R T,
                                                          SameViews
                                                              Q R ∧
                                                            hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a) ∧
                                                  (∀ (I : X → X → Prop),
                                                      root
                                                          (State.Links
                                                            K)
                                                          I →
                                                        ∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            root R (build I R) ∧
                                                              good (build I R) ∧
                                                                (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
                                                                  ∀ (i x a : X),
                                                                    row I i →
                                                                      row R x →
                                                                        compute i x a → row (build I R) a) ∧
                                                    (∀ (I : X → X → Prop),
                                                        root
                                                            (State.Links
                                                              K)
                                                            I →
                                                          ∀ (u v : X),
                                                            build I
                                                                (State.Links
                                                                  K)
                                                                u v ↔
                                                              I u v) ∧
                                                      (∀ (I J : X → X → Prop),
                                                          root
                                                              (State.Links
                                                                K)
                                                              I →
                                                            root
                                                                (State.Links
                                                                  K)
                                                                J →
                                                              ∀ (R S : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  SameViews
                                                                      Q S →
                                                                    (∀ (u v : X), R u v ↔ S u v) →
                                                                      ((∀ (u v : X),
                                                                          build I R u v ↔ build J S u v) ↔
                                                                        (∀ (u v : X), I u v ↔ J u v) ∨
                                                                          good R)) ∧
                                                        (∀ (R : X → X → Prop),
                                                            SameViews
                                                                Q R →
                                                              (∀ (u v : X),
                                                                  next R u v ↔
                                                                    ∀ (I : X → X → Prop),
                                                                      root
                                                                          (State.Links
                                                                            K)
                                                                          I →
                                                                        build I R u v) ∧
                                                                (good R ↔ ∃ i, next R e i) ∧
                                                                  (¬good R → ∀ (u v : X), ¬next R u v)) ∧
                                                          ((∀ (R : X → X → Prop),
                                                                safe R → root R (next R) ∧ good (next R)) ∧
                                                              ∀ (R S : X → X → Prop),
                                                                safe R →
                                                                  safe S →
                                                                    ((∀ (u v : X), next R u v ↔ next S u v) ↔
                                                                      ∀ (u v : X), R u v ↔ S u v)) ∧
                                                            ∀ (t : X),
                                                              Profile.IntrinsicSum
                                                                  Q e e t →
                                                                ∀ (n : X),
                                                                  Joint.rc_count
                                                                      Q e o n →
                                                                    ∃ j m,
                                                                      Profile.IntrinsicSum
                                                                          Q n e j ∧
                                                                        Joint.rpow_at
                                                                            Q e o t j m ∧
                                                                          ∃ F,
                                                                            trace F n ∧
                                                                              (∀ (I : X → X → Prop),
                                                                                  root
                                                                                      (State.Links
                                                                                        K)
                                                                                      I →
                                                                                    ∀ (R : X → X → Prop),
                                                                                      SameViews
                                                                                          Q R →
                                                                                        safe (F (build I R)) ∧
                                                                                          ∀ (x : X),
                                                                                            row R x →
                                                                                              stage m x
                                                                                                (F
                                                                                                  (build I
                                                                                                    R))) ∧
                                                                                ∀ (I J : X → X → Prop),
                                                                                  root
                                                                                      (State.Links
                                                                                        K)
                                                                                      I →
                                                                                    root
                                                                                        (State.Links
                                                                                          K)
                                                                                        J →
                                                                                      ∀ (R S : X → X → Prop),
                                                                                        SameViews
                                                                                            Q R →
                                                                                          SameViews
                                                                                              Q S →
                                                                                            (∀ (u v : X),
                                                                                                R u v ↔
                                                                                                  S u v) →
                                                                                              ((∀ (u v : X),
                                                                                                  F
                                                                                                      (build I
                                                                                                        R)
                                                                                                      u v ↔
                                                                                                    F
                                                                                                      (build J
                                                                                                        S)
                                                                                                      u v) ↔
                                                                                                (∀ (u v : X),
                                                                                                    I u v ↔
                                                                                                      J u v) ∨
                                                                                                  good R)) ∧
                                              (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                                have flip := fun A i j => A j i;
                                                have diag := fun A =>
                                                  ReadThrough
                                                    Q A (flip A);
                                                have pos := fun A =>
                                                  SameViews
                                                      Q A ∧
                                                    ∃ z, A z z;
                                                have root := fun A B =>
                                                  SameViews
                                                      Q B ∧
                                                    equal
                                                      (ReadThrough
                                                        Q B B)
                                                      A;
                                                have respects := fun F =>
                                                  (∀ (R : X → X → Prop),
                                                      SameViews
                                                          Q R →
                                                        pos (F R)) ∧
                                                    (∀ (R S : X → X → Prop),
                                                        SameViews
                                                            Q R →
                                                          SameViews
                                                              Q S →
                                                            equal R S → equal (F R) (F S)) ∧
                                                      ∀ (R S : X → X → Prop),
                                                        SameViews
                                                            Q R →
                                                          SameViews
                                                              Q S →
                                                            equal
                                                              (ReadThrough
                                                                Q (F R) (F S))
                                                              (F
                                                                (ReadThrough
                                                                  Q R S));
                                                have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
                                                have stage := fun d x T =>
                                                  SameViews
                                                      Q T ∧
                                                    ∃ a,
                                                      move T e a ∧
                                                        Joint.rpow_at
                                                          Q e o a d x;
                                                have level := fun d R T =>
                                                  SameViews
                                                      Q R ∧
                                                    ∃ x, move R e x ∧ stage d x T;
                                                have carries := fun A B =>
                                                  ∀ (x y u v p q : X),
                                                    move A x u →
                                                      move A y v →
                                                        Joint.ap_value
                                                            Q e o x y p →
                                                          Joint.ap_value
                                                              Q e o u v q →
                                                            move B p q;
                                                have edge := fun R S A =>
                                                  SameViews
                                                      Q A ∧
                                                    equal
                                                      (ReadThrough
                                                        Q R A)
                                                      S;
                                                (∀ (R : X → X → Prop),
                                                    SameViews
                                                        Q R →
                                                      pos (diag R) ∧
                                                        SameViews
                                                            Q (flip R) ∧
                                                          equal (diag R) (diag (flip R)) ∧
                                                            (∀ (x : X),
                                                                move R e x →
                                                                  ∀ (p : X),
                                                                    move (diag R) e p ↔
                                                                      Joint.ap_value
                                                                        Q e o x x p) ∧
                                                              ∀ (S : X → X → Prop),
                                                                SameViews
                                                                    Q S →
                                                                  (carries R S ↔ equal (diag R) S)) ∧
                                                  (respects diag ∧
                                                      equal (diag Q) Q ∧
                                                        (∀ (R : X → X → Prop),
                                                            pos R →
                                                              equal (diag R)
                                                                (ReadThrough
                                                                  Q R R)) ∧
                                                          (∀ (R : X → X → Prop),
                                                              pos R ↔
                                                                ∃ T,
                                                                  SameViews
                                                                      Q T ∧
                                                                    equal (diag T) R) ∧
                                                            ∀ (R T : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                root R T → root (diag R) (diag T)) ∧
                                                    (∀ (R : X → X → Prop),
                                                        SameViews
                                                            Q R →
                                                          pos (magnitude R) ∧
                                                            root (diag R) (magnitude R) ∧
                                                              (∀ (T : X → X → Prop),
                                                                  root R T → equal (diag T) (magnitude R)) ∧
                                                                (∀ (U : X → X → Prop),
                                                                    root (diag R) U →
                                                                      ((∃ z, U z z) ↔
                                                                        equal (magnitude R) U)) ∧
                                                                  ((∃ z, R z z) ↔ equal (magnitude R) R)) ∧
                                                      (respects magnitude ∧
                                                          (∀ (R S : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                SameViews
                                                                    Q S →
                                                                  (equal (magnitude R) (magnitude S) ↔
                                                                    equal (diag R) (diag S))) ∧
                                                            ∀ (R : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                equal (magnitude R) (magnitude (flip R))) ∧
                                                        (∀ (F : (X → X → Prop) → X → X → Prop),
                                                            respects F →
                                                              ((∀ (R : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      equal (F R) (F (flip R))) ↔
                                                                  ∀ (R : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      equal (F R) (F (magnitude R))) ∧
                                                                ((∀ (R : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      equal (F R) (magnitude R)) ↔
                                                                  (∀ (R : X → X → Prop),
                                                                      SameViews
                                                                          Q R →
                                                                        equal (F R) (F (flip R))) ∧
                                                                    ∀ (R : X → X → Prop),
                                                                      pos R → equal (F R) R)) ∧
                                                          (∀ (F : (X → X → Prop) → X → X → Prop),
                                                              respects F →
                                                                ∀ (d : X) (R T : X → X → Prop),
                                                                  level d R T → level d (F R) (F T)) ∧
                                                            (∀ (t n d : X),
                                                                Profile.IntrinsicSum
                                                                    Q e e t →
                                                                  Joint.rpow_at
                                                                      Q e o t n d →
                                                                    ∀ (R T U : X → X → Prop),
                                                                      level d R T →
                                                                        level d R U →
                                                                          pos T → pos U → equal T U) ∧
                                                              (∀ (t n d m : X),
                                                                  Profile.IntrinsicSum
                                                                      Q e e t →
                                                                    Joint.rpow_at
                                                                        Q e o t n d →
                                                                      Profile.IntrinsicSum
                                                                          Q d d m →
                                                                        ∀ (R : X → X → Prop),
                                                                          SameViews
                                                                              Q R →
                                                                            (∃ T, level m R T) ∧
                                                                              (∀ (T : X → X → Prop),
                                                                                  level m R T →
                                                                                    ∀ (U : X → X → Prop),
                                                                                      pos U ∧
                                                                                          level d
                                                                                            (magnitude R) U ↔
                                                                                        equal (diag T) U) ∧
                                                                                (pos R →
                                                                                  ∀ (U : X → X → Prop),
                                                                                    pos U ∧ level d R U ↔
                                                                                      ∃ T,
                                                                                        level m R T ∧
                                                                                          equal (diag T) U)) ∧
                                                                ((∀ (R S : X → X → Prop),
                                                                      SameViews
                                                                          Q R →
                                                                        SameViews
                                                                            Q S →
                                                                          ∃ A,
                                                                            edge R S A ∧
                                                                              ∀ (B : X → X → Prop),
                                                                                edge R S B ↔ equal A B) ∧
                                                                    (∀ (R S T A B : X → X → Prop),
                                                                        SameViews
                                                                            Q R →
                                                                          edge R S A →
                                                                            edge S T B →
                                                                              edge R T
                                                                                (ReadThrough
                                                                                  Q A B)) ∧
                                                                      (∀ (R S A B : X → X → Prop),
                                                                          SameViews
                                                                              Q R →
                                                                            edge R S A →
                                                                              edge S R B →
                                                                                equal
                                                                                    (ReadThrough
                                                                                      Q A B)
                                                                                    Q ∧
                                                                                  equal
                                                                                    (ReadThrough
                                                                                      Q B A)
                                                                                    Q) ∧
                                                                        ∀ (R T : X → X → Prop),
                                                                          SameViews
                                                                              Q R →
                                                                            root R T →
                                                                              ∀ (A : X → X → Prop),
                                                                                edge T R A ↔ equal T A) ∧
                                                                  (∀ (F : (X → X → Prop) → X → X → Prop),
                                                                      respects F →
                                                                        (∀ (R S A : X → X → Prop),
                                                                            SameViews
                                                                                Q R →
                                                                              edge R S A →
                                                                                edge (F R) (F S) (F A)) ∧
                                                                          (∀ (R S U V A B : X → X → Prop),
                                                                              SameViews
                                                                                  Q R →
                                                                                SameViews
                                                                                    Q U →
                                                                                  edge R S A →
                                                                                    edge U V B →
                                                                                      equal (F R) (F U) →
                                                                                        (equal (F S) (F V) ↔
                                                                                          equal (F A)
                                                                                            (F B))) ∧
                                                                            ∀ (R S A B : X → X → Prop),
                                                                              SameViews
                                                                                  Q R →
                                                                                edge R S A →
                                                                                  edge S R B →
                                                                                    equal
                                                                                        (ReadThrough
                                                                                          Q (F A) (F B))
                                                                                        Q ∧
                                                                                      equal
                                                                                        (ReadThrough
                                                                                          Q (F B) (F A))
                                                                                        Q) ∧
                                                                    (∀ (F : (X → X → Prop) → X → X → Prop),
                                                                        respects F →
                                                                          ∀ (t n d : X),
                                                                            Profile.IntrinsicSum
                                                                                Q e e t →
                                                                              Joint.rpow_at
                                                                                  Q e o t n d →
                                                                                ∀ (R S T U : X → X → Prop),
                                                                                  level d R T →
                                                                                    level d S U →
                                                                                      (equal (F R) (F S) ↔
                                                                                          equal (F T) (F U)) ∧
                                                                                        (equal (F R) Q ↔
                                                                                            equal (F T) Q) ∧
                                                                                          ∀
                                                                                            (A B :
                                                                                              X → X → Prop),
                                                                                            edge R T A →
                                                                                              edge S U B →
                                                                                                equal (F R)
                                                                                                    (F S) →
                                                                                                  equal (F A)
                                                                                                    (F B)) ∧
                                                                      (∀ (F : (X → X → Prop) → X → X → Prop),
                                                                          respects F →
                                                                            equal
                                                                                (F
                                                                                  (State.Links
                                                                                    K))
                                                                                Q ∧
                                                                              equal
                                                                                  (F
                                                                                    (State.Links
                                                                                      L))
                                                                                  Q ∧
                                                                                ∀ (t n d : X),
                                                                                  Profile.IntrinsicSum
                                                                                      Q e e t →
                                                                                    Joint.rpow_at
                                                                                        Q e o t n d →
                                                                                      ∀ (R T : X → X → Prop),
                                                                                        equal R
                                                                                              (State.Links
                                                                                                K) ∨
                                                                                            equal R
                                                                                              (State.Links
                                                                                                L) →
                                                                                          level d R T →
                                                                                            equal (F T) Q ∧
                                                                                              (∀
                                                                                                  (A :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  edge R T A →
                                                                                                    equal
                                                                                                      (F A)
                                                                                                      Q) ∧
                                                                                                ∀
                                                                                                  (B :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  edge T R B →
                                                                                                    equal
                                                                                                      (F B)
                                                                                                      Q) ∧
                                                                        (∀
                                                                            (F :
                                                                              (X → X → Prop) → X → X → Prop),
                                                                            respects F →
                                                                              ∀ (R S A B : X → X → Prop),
                                                                                SameViews
                                                                                    Q R →
                                                                                  edge R S A →
                                                                                    edge S R B →
                                                                                      (equal (F A) Q ↔
                                                                                          equal (F R) (F S)) ∧
                                                                                        (equal (F A) (F B) ↔
                                                                                          equal (F R)
                                                                                            (F S))) ∧
                                                                          ∃ t R A B,
                                                                            Profile.IntrinsicSum
                                                                                Q e e t ∧
                                                                              move R e t ∧
                                                                                pos R ∧
                                                                                  edge Q R A ∧
                                                                                    edge R Q B ∧
                                                                                      equal (magnitude R) R ∧
                                                                                        ¬equal R Q ∧
                                                                                          ¬equal (magnitude A)
                                                                                              (magnitude B)) ∧
                                                (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                                  have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                                  have stage := fun d x T =>
                                                    SameViews
                                                        Q T ∧
                                                      ∃ a,
                                                        move T e a ∧
                                                          Joint.rpow_at
                                                            Q e o a d x;
                                                  have level := fun d R T =>
                                                    SameViews
                                                        Q R ∧
                                                      ∃ x, move R e x ∧ stage d x T;
                                                  have root := fun A B =>
                                                    SameViews
                                                        Q B ∧
                                                      equal
                                                        (ReadThrough
                                                          Q B B)
                                                        A;
                                                  have edge := fun R S A =>
                                                    SameViews
                                                        Q A ∧
                                                      equal
                                                        (ReadThrough
                                                          Q R A)
                                                        S;
                                                  have compare := fun d R U V B =>
                                                    SameViews
                                                        Q B ∧
                                                      level d
                                                        (ReadThrough
                                                          Q R B)
                                                        (ReadThrough
                                                          Q U V);
                                                  have bit := fun B b =>
                                                    B e e ∧
                                                        LocalBook.SameRow Q b
                                                          e ∨
                                                      ¬B e e ∧
                                                        LocalBook.SameRow Q b
                                                          o;
                                                  have finds := fun d R P => ∃ U, level d R U ∧ P U;
                                                  have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
                                                  have weight := fun d R i j b =>
                                                    occurs d R i j ∧
                                                        LocalBook.SameRow Q b
                                                          e ∨
                                                      ¬occurs d R i j ∧
                                                        LocalBook.SameRow Q b
                                                          o;
                                                  have fold := fun d R i j c =>
                                                    ∀ (H : X → (X → X → Prop) → X → Prop),
                                                      (∀ (k : X) (A : X → X → Prop) (b : X),
                                                          LocalBook.SameRow Q k
                                                              e →
                                                            SameViews
                                                                Q A →
                                                              A i j ∧
                                                                    LocalBook.SameRow
                                                                      Q b e ∨
                                                                  ¬A i j ∧
                                                                    LocalBook.SameRow
                                                                      Q b o →
                                                                H k A b) →
                                                        (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                                                            Profile.IntrinsicSum
                                                                Q k k l →
                                                              SameViews
                                                                  Q A →
                                                                root A S →
                                                                  root A T →
                                                                    ¬equal S T →
                                                                      H k S a →
                                                                        H k T b →
                                                                          Profile.IntrinsicSum
                                                                              Q a b z →
                                                                            H l A z) →
                                                          H d R c;
                                                  have table := fun p i j =>
                                                    Joint.ap_value
                                                      Q e o i j p;
                                                  (∀ (t : X),
                                                      Profile.IntrinsicSum
                                                          Q e e t →
                                                        ¬LocalBook.SameRow Q e
                                                              o ∧
                                                          ∀ (b : X),
                                                            Joint.rc_count
                                                                  Q e o b ∧
                                                                Joint.ro_less
                                                                  Q e o b t ↔
                                                              LocalBook.SameRow
                                                                  Q b o ∨
                                                                LocalBook.SameRow
                                                                  Q b e) ∧
                                                    ((∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            ∀ (T : X → X → Prop), level e R T ↔ equal R T) ∧
                                                        ∀ (d : X) (R S T U : X → X → Prop),
                                                          level d R T → level d S U → equal T U → equal R S) ∧
                                                      (∀ (d m : X),
                                                          Joint.rc_count
                                                              Q e o d →
                                                            Profile.IntrinsicSum
                                                                Q d d m →
                                                              ∀ (R : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  ∀ (T : X → X → Prop),
                                                                    level m R T ↔
                                                                      ∃ S, root R S ∧ level d S T) ∧
                                                        (∀ (d : X) (R S T U V : X → X → Prop),
                                                            SameViews
                                                                Q R →
                                                              root R S →
                                                                root R T →
                                                                  level d S U →
                                                                    level d T V →
                                                                      ∀ (B : X → X → Prop),
                                                                        compare d R U V B ↔ edge S T B) ∧
                                                          (∀ (R S T : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                root R S →
                                                                  root R T →
                                                                    (equal S T ∨ ¬equal S T) ∧
                                                                      ∀ (B : X → X → Prop),
                                                                        edge S T B →
                                                                          (B e e ↔ equal S T) ∧
                                                                            (equal B
                                                                                  (State.Links
                                                                                    L) ↔
                                                                                equal S T) ∧
                                                                              (equal B
                                                                                  (State.Links
                                                                                    K) ↔
                                                                                ¬equal S T)) ∧
                                                            (∀ (R : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  ∀ (P : (X → X → Prop) → Prop),
                                                                    (∀ (A B : X → X → Prop),
                                                                        equal A B → (P A ↔ P B)) →
                                                                      (finds e R P ↔ P R)) ∧
                                                              (∀ (R : X → X → Prop),
                                                                  SameViews
                                                                      Q R →
                                                                    ∃ S T,
                                                                      root R S ∧
                                                                        root R T ∧
                                                                          ¬equal S T ∧
                                                                            (∀ (A : X → X → Prop),
                                                                                root R A →
                                                                                  equal S A ∨ equal T A) ∧
                                                                              ∀ (t n d m : X),
                                                                                Profile.IntrinsicSum
                                                                                    Q e e t →
                                                                                  Joint.rpow_at
                                                                                      Q e o t n d →
                                                                                    Profile.IntrinsicSum
                                                                                        Q d d m →
                                                                                      (∃ U, level d S U) ∧
                                                                                        (∃ V, level d T V) ∧
                                                                                          (∀
                                                                                              (U :
                                                                                                X → X → Prop),
                                                                                              level m R U ↔
                                                                                                level d S U ∨
                                                                                                  level d T
                                                                                                    U) ∧
                                                                                            (∀
                                                                                                (U V :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                level d S U →
                                                                                                  level d T
                                                                                                      V →
                                                                                                    ¬equal U
                                                                                                        V) ∧
                                                                                              ∀
                                                                                                (P :
                                                                                                  (X →
                                                                                                      X →
                                                                                                        Prop) →
                                                                                                    Prop),
                                                                                                finds m R P ↔
                                                                                                  finds d S
                                                                                                      P ∨
                                                                                                    finds d T
                                                                                                      P) ∧
                                                                (∀ (t : X),
                                                                    Profile.IntrinsicSum
                                                                        Q e e t →
                                                                      ∀ (d : X) (R S T U V : X → X → Prop),
                                                                        SameViews
                                                                            Q R →
                                                                          root R S →
                                                                            root R T →
                                                                              level d S U →
                                                                                level d T V →
                                                                                  ∃ B b,
                                                                                    compare d R U V B ∧
                                                                                      bit B b ∧
                                                                                        Joint.rc_count
                                                                                            Q e o b ∧
                                                                                          Joint.ro_less
                                                                                              Q e o b t ∧
                                                                                            (∀
                                                                                                (C :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                compare d R U
                                                                                                    V C ↔
                                                                                                  equal B C) ∧
                                                                                              (∀ (c : X),
                                                                                                  bit B c ↔
                                                                                                    LocalBook.SameRow
                                                                                                      Q b c) ∧
                                                                                                (B e e ↔
                                                                                                    equal S
                                                                                                      T) ∧
                                                                                                  (LocalBook.SameRow
                                                                                                        Q b
                                                                                                        e ↔
                                                                                                      equal S
                                                                                                        T) ∧
                                                                                                    (LocalBook.SameRow
                                                                                                          Q b
                                                                                                          o ↔
                                                                                                        ¬equal
                                                                                                            S
                                                                                                            T) ∧
                                                                                                      (equal B
                                                                                                            (State.Links
                                                                                                              L) ↔
                                                                                                          equal
                                                                                                            S
                                                                                                            T) ∧
                                                                                                        (equal
                                                                                                            B
                                                                                                            (State.Links
                                                                                                              K) ↔
                                                                                                          ¬equal
                                                                                                              S
                                                                                                              T)) ∧
                                                                  (∀ (d m : X),
                                                                      Joint.rc_count
                                                                          Q e o d →
                                                                        Profile.IntrinsicSum
                                                                            Q d d m →
                                                                          ∀ (R U V W A B : X → X → Prop),
                                                                            level m R U →
                                                                              level m R V →
                                                                                level m R W →
                                                                                  compare d R U V A →
                                                                                    compare d R V W B →
                                                                                      compare d R U W
                                                                                        (ReadThrough
                                                                                          Q A B)) ∧
                                                                    (∀ (i j : X),
                                                                        ∃ p,
                                                                          Joint.ap_value
                                                                              Q e o i j p ∧
                                                                            ((LocalBook.SameRow
                                                                                  Q p o ∧
                                                                                ∀ (T : X → X → Prop),
                                                                                  SameViews
                                                                                      Q T →
                                                                                    ¬T i j) ∨
                                                                              ¬LocalBook.SameRow
                                                                                    Q p o ∧
                                                                                ∃ a T,
                                                                                  Joint.am_mul
                                                                                      Q e o a p e ∧
                                                                                    SameViews
                                                                                        Q T ∧
                                                                                      T i j ∧
                                                                                        move T e a ∧
                                                                                          (∀
                                                                                              (U :
                                                                                                X → X → Prop),
                                                                                              SameViews
                                                                                                  Q U →
                                                                                                (U i j ↔
                                                                                                  equal T
                                                                                                    U)) ∧
                                                                                            ∀ (d : X)
                                                                                              (R :
                                                                                                X → X → Prop),
                                                                                              SameViews
                                                                                                  Q R →
                                                                                                ∀ (x : X),
                                                                                                  move R e x →
                                                                                                    ((∃ U,
                                                                                                        level
                                                                                                            d
                                                                                                            R
                                                                                                            U ∧
                                                                                                          U i
                                                                                                            j) ↔
                                                                                                      Joint.rpow_at
                                                                                                        Q e o
                                                                                                        a d
                                                                                                        x))) ∧
                                                                      (∀ (d : X),
                                                                          Joint.rc_count
                                                                              Q e o d →
                                                                            ∀ (R : X → X → Prop),
                                                                              SameViews
                                                                                  Q R →
                                                                                ∀ (i j : X),
                                                                                  occurs d R i j ∨
                                                                                    ¬occurs d R i j) ∧
                                                                        (∀ (t : X),
                                                                            Profile.IntrinsicSum
                                                                                Q e e t →
                                                                              ∀ (d : X),
                                                                                Joint.rc_count
                                                                                    Q e o d →
                                                                                  ∀ (R : X → X → Prop),
                                                                                    SameViews
                                                                                        Q R →
                                                                                      ∀ (i j : X),
                                                                                        ∃ b,
                                                                                          weight d R i j b ∧
                                                                                            Joint.rc_count
                                                                                                Q e o b ∧
                                                                                              Joint.ro_less
                                                                                                  Q e o b t ∧
                                                                                                ∀ (c : X),
                                                                                                  weight d R i
                                                                                                      j c ↔
                                                                                                    LocalBook.SameRow
                                                                                                      Q b c) ∧
                                                                          (∀ (d : X),
                                                                              LocalBook.SameRow
                                                                                  Q d e →
                                                                                ∀ (R : X → X → Prop),
                                                                                  SameViews
                                                                                      Q R →
                                                                                    ∀ (i j : X),
                                                                                      occurs d R i j ↔
                                                                                        R i j) ∧
                                                                            (∀ (R S T : X → X → Prop),
                                                                                SameViews
                                                                                    Q R →
                                                                                  root R S →
                                                                                    root R T →
                                                                                      ¬equal S T →
                                                                                        ∀ (d m : X),
                                                                                          Joint.rc_count
                                                                                              Q e o d →
                                                                                            Profile.IntrinsicSum
                                                                                                Q d d m →
                                                                                              ∀ (i j : X),
                                                                                                (occurs m R i
                                                                                                      j ↔
                                                                                                    occurs d S
                                                                                                        i j ∨
                                                                                                      occurs d
                                                                                                        T i
                                                                                                        j) ∧
                                                                                                  ¬(occurs d S
                                                                                                          i
                                                                                                          j ∧
                                                                                                        occurs
                                                                                                          d T
                                                                                                          i
                                                                                                          j) ∧
                                                                                                    ∀
                                                                                                      (a b :
                                                                                                        X),
                                                                                                      weight d
                                                                                                          S i
                                                                                                          j
                                                                                                          a →
                                                                                                        weight
                                                                                                            d
                                                                                                            T
                                                                                                            i
                                                                                                            j
                                                                                                            b →
                                                                                                          ∀
                                                                                                            (c :
                                                                                                              X),
                                                                                                            weight
                                                                                                                m
                                                                                                                R
                                                                                                                i
                                                                                                                j
                                                                                                                c ↔
                                                                                                              Profile.IntrinsicSum
                                                                                                                Q
                                                                                                                a
                                                                                                                b
                                                                                                                c) ∧
                                                                              (∀ (d : X) (R : X → X → Prop)
                                                                                  (i j c : X),
                                                                                  fold d R i j c →
                                                                                    Joint.rc_count
                                                                                        Q e o d ∧
                                                                                      weight d R i j c) ∧
                                                                                (∀ (t n d : X),
                                                                                    Profile.IntrinsicSum
                                                                                        Q e e t →
                                                                                      Joint.rpow_at
                                                                                          Q e o t n d →
                                                                                        ∀ (R : X → X → Prop),
                                                                                          SameViews
                                                                                              Q R →
                                                                                            ∀ (i j : X),
                                                                                              (∀ (c : X),
                                                                                                  fold d R i j
                                                                                                      c ↔
                                                                                                    weight d R
                                                                                                      i j c) ∧
                                                                                                ∃ b,
                                                                                                  fold d R i j
                                                                                                      b ∧
                                                                                                    Joint.rc_count
                                                                                                        Q e o
                                                                                                        b ∧
                                                                                                      Joint.ro_less
                                                                                                          Q e
                                                                                                          o b
                                                                                                          t ∧
                                                                                                        ∀
                                                                                                          (c :
                                                                                                            X),
                                                                                                          fold
                                                                                                              d
                                                                                                              R
                                                                                                              i
                                                                                                              j
                                                                                                              c ↔
                                                                                                            LocalBook.SameRow
                                                                                                              Q
                                                                                                              b
                                                                                                              c) ∧
                                                                                  (∀ (R : X → X → Prop),
                                                                                      SameViews
                                                                                          Q R →
                                                                                        ∃ S T,
                                                                                          root R S ∧
                                                                                            root R T ∧
                                                                                              ¬equal S T ∧
                                                                                                ∀
                                                                                                  (t n d m :
                                                                                                    X),
                                                                                                  Profile.IntrinsicSum
                                                                                                      Q e e
                                                                                                      t →
                                                                                                    Joint.rpow_at
                                                                                                        Q e o
                                                                                                        t n
                                                                                                        d →
                                                                                                      Profile.IntrinsicSum
                                                                                                          Q d
                                                                                                          d
                                                                                                          m →
                                                                                                        ∃ j k,
                                                                                                          fold
                                                                                                              m
                                                                                                              R
                                                                                                              e
                                                                                                              j
                                                                                                              e ∧
                                                                                                            fold
                                                                                                                d
                                                                                                                S
                                                                                                                e
                                                                                                                j
                                                                                                                e ∧
                                                                                                              fold
                                                                                                                  d
                                                                                                                  T
                                                                                                                  e
                                                                                                                  j
                                                                                                                  o ∧
                                                                                                                fold
                                                                                                                    m
                                                                                                                    R
                                                                                                                    e
                                                                                                                    k
                                                                                                                    e ∧
                                                                                                                  fold
                                                                                                                      d
                                                                                                                      S
                                                                                                                      e
                                                                                                                      k
                                                                                                                      o ∧
                                                                                                                    fold
                                                                                                                        d
                                                                                                                        T
                                                                                                                        e
                                                                                                                        k
                                                                                                                        e ∧
                                                                                                                      ¬LocalBook.SameRow
                                                                                                                          Q
                                                                                                                          j
                                                                                                                          k) ∧
                                                                                    ∀ (t n d : X),
                                                                                      Profile.IntrinsicSum
                                                                                          Q e e t →
                                                                                        Joint.rpow_at
                                                                                            Q e o t n d →
                                                                                          ∀
                                                                                            (R :
                                                                                              X → X → Prop),
                                                                                            SameViews
                                                                                                Q R →
                                                                                              (∀ (i j p : X),
                                                                                                  Joint.ap_value
                                                                                                      Q e o i
                                                                                                      j p →
                                                                                                    (fold d R
                                                                                                        i j
                                                                                                        e ↔
                                                                                                      level d
                                                                                                        R
                                                                                                        (table
                                                                                                          p))) ∧
                                                                                                (∀
                                                                                                    (U :
                                                                                                      X →
                                                                                                        X →
                                                                                                          Prop),
                                                                                                    level d R
                                                                                                        U ↔
                                                                                                      ∃ j p,
                                                                                                        Joint.ap_value
                                                                                                            Q
                                                                                                            e
                                                                                                            o
                                                                                                            e
                                                                                                            j
                                                                                                            p ∧
                                                                                                          fold
                                                                                                              d
                                                                                                              R
                                                                                                              e
                                                                                                              j
                                                                                                              e ∧
                                                                                                            equal
                                                                                                              U
                                                                                                              (table
                                                                                                                p)) ∧
                                                                                                  ∀
                                                                                                    (P :
                                                                                                      (X →
                                                                                                          X →
                                                                                                            Prop) →
                                                                                                        Prop),
                                                                                                    (∀
                                                                                                        (U V :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop),
                                                                                                        equal
                                                                                                            U
                                                                                                            V →
                                                                                                          (P
                                                                                                              U ↔
                                                                                                            P
                                                                                                              V)) →
                                                                                                      (finds d
                                                                                                          R
                                                                                                          P ↔
                                                                                                        ∃ j p,
                                                                                                          Joint.ap_value
                                                                                                              Q
                                                                                                              e
                                                                                                              o
                                                                                                              e
                                                                                                              j
                                                                                                              p ∧
                                                                                                            fold
                                                                                                                d
                                                                                                                R
                                                                                                                e
                                                                                                                j
                                                                                                                e ∧
                                                                                                              P
                                                                                                                (table
                                                                                                                  p))) ∧
                                                  (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                                    have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                                    have stage := fun d x T =>
                                                      SameViews
                                                          Q T ∧
                                                        ∃ a,
                                                          move T e a ∧
                                                            Joint.rpow_at
                                                              Q e o a d x;
                                                    have level := fun d R T =>
                                                      SameViews
                                                          Q R ∧
                                                        ∃ x, move R e x ∧ stage d x T;
                                                    have root := fun A B =>
                                                      SameViews
                                                          Q B ∧
                                                        equal
                                                          (ReadThrough
                                                            Q B B)
                                                          A;
                                                    have edge := fun R S A =>
                                                      SameViews
                                                          Q A ∧
                                                        equal
                                                          (ReadThrough
                                                            Q R A)
                                                          S;
                                                    have stable := fun F =>
                                                      ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                                                    have binary := fun d R F =>
                                                      stable F ∧
                                                        ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
                                                    have same := fun d F U V =>
                                                      ∀ (A : X → X → Prop),
                                                        level d Q A →
                                                          (F
                                                              (ReadThrough
                                                                Q A U) ↔
                                                            F
                                                              (ReadThrough
                                                                Q A V));
                                                    have holds := fun d R F A =>
                                                      ∀ (U : X → X → Prop),
                                                        level d R U →
                                                          (F U ↔
                                                            F
                                                              (ReadThrough
                                                                Q U A));
                                                    have lower := fun F R => ∃ U, root R U ∧ F U;
                                                    have finds := fun d R P => ∃ U, level d R U ∧ P U;
                                                    have cut := fun t n d R F j k q h G =>
                                                      Profile.IntrinsicSum
                                                          Q j k n ∧
                                                        Joint.rpow_at
                                                            Q e o t j q ∧
                                                          Joint.rpow_at
                                                              Q e o t k h ∧
                                                            binary q R G ∧
                                                              (∀ (U : X → X → Prop),
                                                                  level d R U ↔
                                                                    ∃ A, level q R A ∧ level h A U) ∧
                                                                (∀ (A : X → X → Prop),
                                                                    level q R A →
                                                                      ∀ (U : X → X → Prop),
                                                                        level h A U → (F U ↔ G A)) ∧
                                                                  (∀ (A B : X → X → Prop),
                                                                      level q R A →
                                                                        level q R B →
                                                                          (same q G A B ↔ equal A B)) ∧
                                                                    ∀ (A B U V : X → X → Prop),
                                                                      level q R A →
                                                                        level q R B →
                                                                          level h A U →
                                                                            level h B V →
                                                                              (same d F U V ↔ equal A B);
                                                    have opposite := fun x y =>
                                                      ∃ a b c g,
                                                        Joint.ap_value
                                                            Q e o x e a ∧
                                                          Joint.ap_value
                                                              Q e o x f b ∧
                                                            Joint.ap_value
                                                                Q e o y e c ∧
                                                              Joint.ap_value
                                                                  Q e o y f g ∧
                                                                Profile.IntrinsicSum
                                                                    Q a c o ∧
                                                                  Profile.IntrinsicSum
                                                                    Q b g o;
                                                    have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
                                                    have paired := fun U =>
                                                      ReadThrough
                                                        Q U (cross U);
                                                    have factors := fun d R F =>
                                                      ∃ G,
                                                        stable G ∧
                                                          ∀ (U : X → X → Prop),
                                                            level d R U → (F U ↔ G (paired U));
                                                    have ask := fun S j U =>
                                                      ReadThrough
                                                        Q U
                                                        (ReadThrough
                                                          Q S U)
                                                        e j;
                                                    (∀ (d : X),
                                                        Joint.rc_count
                                                            Q e o d →
                                                          level d Q Q) ∧
                                                      (∀ (d m : X),
                                                          Joint.rc_count
                                                              Q e o d →
                                                            Profile.IntrinsicSum
                                                                Q d d m →
                                                              ∀ (R U : X → X → Prop),
                                                                level m R U ↔
                                                                  SameViews
                                                                      Q U ∧
                                                                    level d R
                                                                      (ReadThrough
                                                                        Q U U)) ∧
                                                        (∀ (d : X) (R U V A : X → X → Prop),
                                                            level d R U →
                                                              edge U V A → (level d R V ↔ level d Q A)) ∧
                                                          (∀ (d : X) (R U V : X → X → Prop),
                                                              level d R U →
                                                                level d R V →
                                                                  ∃ A,
                                                                    level d Q A ∧
                                                                      edge U V A ∧
                                                                        ∀ (B : X → X → Prop),
                                                                          edge U V B ↔ equal A B) ∧
                                                            (∀ (t n d : X),
                                                                Profile.IntrinsicSum
                                                                    Q e e t →
                                                                  Joint.rpow_at
                                                                      Q e o t n d →
                                                                    ∀ (A : X → X → Prop),
                                                                      level d Q A →
                                                                        ¬equal A Q →
                                                                          ∀ (H : (X → X → Prop) → Prop),
                                                                            stable H →
                                                                              H A →
                                                                                (∀ (B : X → X → Prop),
                                                                                    SameViews
                                                                                        Q B →
                                                                                      H B →
                                                                                        H
                                                                                          (ReadThrough
                                                                                            Q B B)) →
                                                                                  H
                                                                                    (State.Links
                                                                                      K)) ∧
                                                              (∀ (d : X) (R U V A : X → X → Prop),
                                                                  level d R U →
                                                                    level d R V →
                                                                      edge U V A →
                                                                        ∀ (F : (X → X → Prop) → Prop),
                                                                          stable F →
                                                                            (same d F U V ↔ holds d R F A)) ∧
                                                                (∀ (t n d : X),
                                                                    Profile.IntrinsicSum
                                                                        Q e e t →
                                                                      Joint.rpow_at
                                                                          Q e o t n d →
                                                                        ∀ (R : X → X → Prop)
                                                                          (F : (X → X → Prop) → Prop),
                                                                          stable F →
                                                                            ∀ (U V : X → X → Prop),
                                                                              level d R U →
                                                                                level d R V →
                                                                                  same d F U V →
                                                                                    ¬equal U V →
                                                                                      holds d R F
                                                                                        (State.Links
                                                                                          K)) ∧
                                                                  (∀ (t n d : X),
                                                                      Profile.IntrinsicSum
                                                                          Q e e t →
                                                                        Joint.rpow_at
                                                                            Q e o t n d →
                                                                          ∀ (R : X → X → Prop),
                                                                            SameViews
                                                                                Q R →
                                                                              ∀ (F : (X → X → Prop) → Prop),
                                                                                binary d R F →
                                                                                  finds d R F ∨
                                                                                    ∀ (U : X → X → Prop),
                                                                                      level d R U → ¬F U) ∧
                                                                    (∀ (U : X → X → Prop),
                                                                        SameViews
                                                                            Q U →
                                                                          root
                                                                              (ReadThrough
                                                                                Q U U)
                                                                              (ReadThrough
                                                                                Q U
                                                                                (State.Links
                                                                                  K)) ∧
                                                                            ¬equal U
                                                                                (ReadThrough
                                                                                  Q U
                                                                                  (State.Links
                                                                                    K))) ∧
                                                                      (∀ (d m : X),
                                                                          Joint.rc_count
                                                                              Q e o d →
                                                                            Profile.IntrinsicSum
                                                                                Q d d m →
                                                                              ∀ (R : X → X → Prop)
                                                                                (F : (X → X → Prop) → Prop),
                                                                                stable F →
                                                                                  (holds m R F
                                                                                      (State.Links
                                                                                        K) ↔
                                                                                    ∀ (U : X → X → Prop),
                                                                                      level m R U →
                                                                                        (F U ↔
                                                                                          lower F
                                                                                            (ReadThrough
                                                                                              Q U U)))) ∧
                                                                        (∀ (t n d : X),
                                                                            Profile.IntrinsicSum
                                                                                Q e e t →
                                                                              Joint.rpow_at
                                                                                  Q e o t n d →
                                                                                ∀ (R : X → X → Prop),
                                                                                  SameViews
                                                                                      Q R →
                                                                                    ∀
                                                                                      (F G :
                                                                                        (X → X → Prop) →
                                                                                          Prop),
                                                                                      binary d R F →
                                                                                        binary d R G →
                                                                                          (∀
                                                                                              (U :
                                                                                                X → X → Prop),
                                                                                              level d R U →
                                                                                                (F U ↔ G U)) ∨
                                                                                            ∃ U,
                                                                                              level d R U ∧
                                                                                                ¬(F U ↔
                                                                                                    G U)) ∧
                                                                          (∀ (t n d : X),
                                                                              Profile.IntrinsicSum
                                                                                  Q e e t →
                                                                                Joint.rpow_at
                                                                                    Q e o t n d →
                                                                                  ∀ (R : X → X → Prop)
                                                                                    (F :
                                                                                      (X → X → Prop) → Prop),
                                                                                    binary d R F →
                                                                                      ∀ (U V : X → X → Prop),
                                                                                        level d R U →
                                                                                          level d R V →
                                                                                            same d F U V ∨
                                                                                              ∃ A,
                                                                                                level d Q A ∧
                                                                                                  ¬(F
                                                                                                        (ReadThrough
                                                                                                          Q A
                                                                                                          U) ↔
                                                                                                      F
                                                                                                        (ReadThrough
                                                                                                          Q A
                                                                                                          V))) ∧
                                                                            (∀ (t n d m : X),
                                                                                Profile.IntrinsicSum
                                                                                    Q e e t →
                                                                                  Joint.rpow_at
                                                                                      Q e o t n d →
                                                                                    Profile.IntrinsicSum
                                                                                        Q d d m →
                                                                                      ∀ (R : X → X → Prop),
                                                                                        SameViews
                                                                                            Q R →
                                                                                          ∀
                                                                                            (F :
                                                                                              (X → X → Prop) →
                                                                                                Prop),
                                                                                            binary m R F →
                                                                                              holds m R F
                                                                                                  (State.Links
                                                                                                    K) ∨
                                                                                                ∃ U,
                                                                                                  level m R
                                                                                                      U ∧
                                                                                                    ¬(F U ↔
                                                                                                        F
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            (State.Links
                                                                                                              K)))) ∧
                                                                              (∀ (d m : X),
                                                                                  Joint.rc_count
                                                                                      Q e o d →
                                                                                    Profile.IntrinsicSum
                                                                                        Q d d m →
                                                                                      ∀ (R : X → X → Prop)
                                                                                        (F :
                                                                                          (X → X → Prop) →
                                                                                            Prop),
                                                                                        binary m R F →
                                                                                          holds m R F
                                                                                              (State.Links
                                                                                                K) →
                                                                                            binary d R
                                                                                                (lower F) ∧
                                                                                              (∀
                                                                                                  (V :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  level d R
                                                                                                      V →
                                                                                                    ∀
                                                                                                      (U :
                                                                                                        X →
                                                                                                          X →
                                                                                                            Prop),
                                                                                                      root V
                                                                                                          U →
                                                                                                        (F U ↔
                                                                                                          lower
                                                                                                            F
                                                                                                            V)) ∧
                                                                                                ∀
                                                                                                  (U V :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  level m R
                                                                                                      U →
                                                                                                    level m R
                                                                                                        V →
                                                                                                      (same m
                                                                                                          F U
                                                                                                          V ↔
                                                                                                        same d
                                                                                                          (lower
                                                                                                            F)
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            U)
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            V
                                                                                                            V))) ∧
                                                                                (∀ (t n d : X),
                                                                                    Profile.IntrinsicSum
                                                                                        Q e e t →
                                                                                      Joint.rpow_at
                                                                                          Q e o t n d →
                                                                                        ∀ (R : X → X → Prop)
                                                                                          (F :
                                                                                            (X → X → Prop) →
                                                                                              Prop),
                                                                                          stable F →
                                                                                            ¬holds d R F
                                                                                                  (State.Links
                                                                                                    K) →
                                                                                              ∀
                                                                                                (U V :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                level d R U →
                                                                                                  level d R
                                                                                                      V →
                                                                                                    (same d F
                                                                                                        U V ↔
                                                                                                      equal U
                                                                                                        V)) ∧
                                                                                  (∀ (t n d : X),
                                                                                      Profile.IntrinsicSum
                                                                                          Q e e t →
                                                                                        Joint.rpow_at
                                                                                            Q e o t n d →
                                                                                          ∀
                                                                                            (R :
                                                                                              X → X → Prop),
                                                                                            SameViews
                                                                                                Q R →
                                                                                              ∀
                                                                                                (F :
                                                                                                  (X →
                                                                                                      X →
                                                                                                        Prop) →
                                                                                                    Prop),
                                                                                                binary d R F →
                                                                                                  ∃ j k q h G,
                                                                                                    cut t n d
                                                                                                      R F j k
                                                                                                      q h G) ∧
                                                                                    (∀ (t n d : X),
                                                                                        Profile.IntrinsicSum
                                                                                            Q e e t →
                                                                                          Joint.rpow_at
                                                                                              Q e o t n d →
                                                                                            ∀
                                                                                              (R :
                                                                                                X → X → Prop),
                                                                                              SameViews
                                                                                                  Q R →
                                                                                                ∀
                                                                                                  (F :
                                                                                                    (X →
                                                                                                        X →
                                                                                                          Prop) →
                                                                                                      Prop)
                                                                                                  (j k q h :
                                                                                                    X)
                                                                                                  (G :
                                                                                                    (X →
                                                                                                        X →
                                                                                                          Prop) →
                                                                                                      Prop),
                                                                                                  cut t n d R
                                                                                                      F j k q
                                                                                                      h G →
                                                                                                    (finds d R
                                                                                                          F ↔
                                                                                                        finds
                                                                                                          q R
                                                                                                          G) ∧
                                                                                                      (∀
                                                                                                          (A :
                                                                                                            X →
                                                                                                              X →
                                                                                                                Prop),
                                                                                                          level
                                                                                                              q
                                                                                                              R
                                                                                                              A →
                                                                                                            (∃
                                                                                                                U,
                                                                                                                level
                                                                                                                  h
                                                                                                                  A
                                                                                                                  U) ∧
                                                                                                              (G
                                                                                                                  A ↔
                                                                                                                ∀
                                                                                                                  (U :
                                                                                                                    X →
                                                                                                                      X →
                                                                                                                        Prop),
                                                                                                                  level
                                                                                                                      h
                                                                                                                      A
                                                                                                                      U →
                                                                                                                    level
                                                                                                                        d
                                                                                                                        R
                                                                                                                        U ∧
                                                                                                                      F
                                                                                                                        U)) ∧
                                                                                                        ∃ I,
                                                                                                          (∀
                                                                                                              (i :
                                                                                                                X),
                                                                                                              Joint.rc_count
                                                                                                                  Q
                                                                                                                  e
                                                                                                                  o
                                                                                                                  i →
                                                                                                                Joint.ro_less
                                                                                                                    Q
                                                                                                                    e
                                                                                                                    o
                                                                                                                    i
                                                                                                                    q →
                                                                                                                  ∃
                                                                                                                    U,
                                                                                                                    I
                                                                                                                      i
                                                                                                                      U) ∧
                                                                                                            (∀
                                                                                                                (U :
                                                                                                                  X →
                                                                                                                    X →
                                                                                                                      Prop),
                                                                                                                level
                                                                                                                    d
                                                                                                                    R
                                                                                                                    U ↔
                                                                                                                  ∃
                                                                                                                    i,
                                                                                                                    I
                                                                                                                      i
                                                                                                                      U) ∧
                                                                                                              ∀
                                                                                                                (i :
                                                                                                                  X)
                                                                                                                (U :
                                                                                                                  X →
                                                                                                                    X →
                                                                                                                      Prop),
                                                                                                                I
                                                                                                                    i
                                                                                                                    U →
                                                                                                                  Joint.rc_count
                                                                                                                      Q
                                                                                                                      e
                                                                                                                      o
                                                                                                                      i ∧
                                                                                                                    Joint.ro_less
                                                                                                                        Q
                                                                                                                        e
                                                                                                                        o
                                                                                                                        i
                                                                                                                        q ∧
                                                                                                                      ∀
                                                                                                                        (l :
                                                                                                                          X)
                                                                                                                        (V :
                                                                                                                          X →
                                                                                                                            X →
                                                                                                                              Prop),
                                                                                                                        I
                                                                                                                            l
                                                                                                                            V →
                                                                                                                          (LocalBook.SameRow
                                                                                                                              Q
                                                                                                                              i
                                                                                                                              l ↔
                                                                                                                            same
                                                                                                                              d
                                                                                                                              F
                                                                                                                              U
                                                                                                                              V)) ∧
                                                                                      ((∀ (x : X),
                                                                                            ∃ y,
                                                                                              opposite x y ∧
                                                                                                ∀ (z : X),
                                                                                                  opposite x
                                                                                                      z ↔
                                                                                                    LocalBook.SameRow
                                                                                                      Q y z) ∧
                                                                                          ∀ (x y : X),
                                                                                            (opposite x y ↔
                                                                                                Profile.IntrinsicSum
                                                                                                  Q x y o) ∧
                                                                                              (opposite x y ↔
                                                                                                ∀ (i : X),
                                                                                                  State.Links
                                                                                                      K x i ↔
                                                                                                    State.Links
                                                                                                      L y
                                                                                                      i)) ∧
                                                                                        (∀ (x n : X),
                                                                                            opposite x n →
                                                                                              ∀ (y : X),
                                                                                                ∃ c b,
                                                                                                  K x y c ∧
                                                                                                    L n y b ∧
                                                                                                      (∀
                                                                                                          (a :
                                                                                                            X),
                                                                                                          K x
                                                                                                              y
                                                                                                              a →
                                                                                                            LocalBook.SameRow
                                                                                                              Q
                                                                                                              a
                                                                                                              c) ∧
                                                                                                        (∀
                                                                                                            (a :
                                                                                                              X),
                                                                                                            L
                                                                                                                n
                                                                                                                y
                                                                                                                a →
                                                                                                              LocalBook.SameRow
                                                                                                                Q
                                                                                                                a
                                                                                                                b) ∧
                                                                                                          Joint.ac_recip
                                                                                                              Q
                                                                                                              e
                                                                                                              o
                                                                                                              c
                                                                                                              b ∧
                                                                                                            Joint.ac_recip
                                                                                                                Q
                                                                                                                e
                                                                                                                o
                                                                                                                b
                                                                                                                c ∧
                                                                                                              (LocalBook.SameRow
                                                                                                                    Q
                                                                                                                    c
                                                                                                                    o ↔
                                                                                                                  State.Links
                                                                                                                    K
                                                                                                                    x
                                                                                                                    y) ∧
                                                                                                                (LocalBook.SameRow
                                                                                                                      Q
                                                                                                                      b
                                                                                                                      o ↔
                                                                                                                    State.Links
                                                                                                                      L
                                                                                                                      n
                                                                                                                      y) ∧
                                                                                                                  ((∀
                                                                                                                      (p
                                                                                                                        z :
                                                                                                                        X),
                                                                                                                      Joint.am_mul
                                                                                                                          Q
                                                                                                                          e
                                                                                                                          o
                                                                                                                          c
                                                                                                                          p
                                                                                                                          z ↔
                                                                                                                        Joint.am_mul
                                                                                                                          Q
                                                                                                                          e
                                                                                                                          o
                                                                                                                          b
                                                                                                                          z
                                                                                                                          p) ↔
                                                                                                                    ¬State.Links
                                                                                                                        K
                                                                                                                        x
                                                                                                                        y)) ∧
                                                                                          (∀
                                                                                              (U :
                                                                                                X → X → Prop),
                                                                                              SameViews
                                                                                                  Q U →
                                                                                                SameViews
                                                                                                    Q
                                                                                                    (cross
                                                                                                      U) ∧
                                                                                                  equal
                                                                                                      (cross
                                                                                                        U)
                                                                                                      (ReadThrough
                                                                                                        Q U
                                                                                                        (State.Links
                                                                                                          K)) ∧
                                                                                                    equal
                                                                                                        (cross
                                                                                                          (cross
                                                                                                            U))
                                                                                                        U ∧
                                                                                                      ¬equal U
                                                                                                            (cross
                                                                                                              U) ∧
                                                                                                        root
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            U)
                                                                                                          (cross
                                                                                                            U)) ∧
                                                                                            (∀
                                                                                                (U :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                SameViews
                                                                                                    Q U →
                                                                                                  SameViews
                                                                                                      Q
                                                                                                      (paired
                                                                                                        U) ∧
                                                                                                    equal
                                                                                                        (paired
                                                                                                          U)
                                                                                                        (cross
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            U)) ∧
                                                                                                      equal
                                                                                                          (cross
                                                                                                            (paired
                                                                                                              U))
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            U) ∧
                                                                                                        ∀
                                                                                                          (V :
                                                                                                            X →
                                                                                                              X →
                                                                                                                Prop),
                                                                                                          SameViews
                                                                                                              Q
                                                                                                              V →
                                                                                                            (equal
                                                                                                                  (cross
                                                                                                                    U)
                                                                                                                  (cross
                                                                                                                    V) ↔
                                                                                                                equal
                                                                                                                  U
                                                                                                                  V) ∧
                                                                                                              (equal
                                                                                                                    (paired
                                                                                                                      U)
                                                                                                                    (paired
                                                                                                                      V) ↔
                                                                                                                  equal
                                                                                                                    (ReadThrough
                                                                                                                      Q
                                                                                                                      U
                                                                                                                      U)
                                                                                                                    (ReadThrough
                                                                                                                      Q
                                                                                                                      V
                                                                                                                      V)) ∧
                                                                                                                (equal
                                                                                                                    (paired
                                                                                                                      U)
                                                                                                                    (paired
                                                                                                                      V) ↔
                                                                                                                  equal
                                                                                                                      U
                                                                                                                      V ∨
                                                                                                                    equal
                                                                                                                      (cross
                                                                                                                        U)
                                                                                                                      V)) ∧
                                                                                              (∀ (d m : X),
                                                                                                  Joint.rc_count
                                                                                                      Q e o
                                                                                                      d →
                                                                                                    Profile.IntrinsicSum
                                                                                                        Q d d
                                                                                                        m →
                                                                                                      ∀
                                                                                                        (R :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop)
                                                                                                        (F :
                                                                                                          (X →
                                                                                                              X →
                                                                                                                Prop) →
                                                                                                            Prop),
                                                                                                        stable
                                                                                                            F →
                                                                                                          (factors
                                                                                                                m
                                                                                                                R
                                                                                                                F ↔
                                                                                                              ∀
                                                                                                                (U :
                                                                                                                  X →
                                                                                                                    X →
                                                                                                                      Prop),
                                                                                                                level
                                                                                                                    m
                                                                                                                    R
                                                                                                                    U →
                                                                                                                  (F
                                                                                                                      U ↔
                                                                                                                    F
                                                                                                                      (cross
                                                                                                                        U))) ∧
                                                                                                            (factors
                                                                                                                  m
                                                                                                                  R
                                                                                                                  F ↔
                                                                                                                holds
                                                                                                                  m
                                                                                                                  R
                                                                                                                  F
                                                                                                                  (State.Links
                                                                                                                    K)) ∧
                                                                                                              (factors
                                                                                                                  m
                                                                                                                  R
                                                                                                                  F ↔
                                                                                                                ∀
                                                                                                                  (A :
                                                                                                                    X →
                                                                                                                      X →
                                                                                                                        Prop),
                                                                                                                  level
                                                                                                                      d
                                                                                                                      R
                                                                                                                      A →
                                                                                                                    ∀
                                                                                                                      (U :
                                                                                                                        X →
                                                                                                                          X →
                                                                                                                            Prop),
                                                                                                                      root
                                                                                                                          A
                                                                                                                          U →
                                                                                                                        (F
                                                                                                                            U ↔
                                                                                                                          lower
                                                                                                                            F
                                                                                                                            A))) ∧
                                                                                                (∀
                                                                                                    (A S :
                                                                                                      X →
                                                                                                        X →
                                                                                                          Prop),
                                                                                                    SameViews
                                                                                                        Q A →
                                                                                                      SameViews
                                                                                                          Q
                                                                                                          S →
                                                                                                        equal
                                                                                                            (ReadThrough
                                                                                                              Q
                                                                                                              (cross
                                                                                                                S)
                                                                                                              (cross
                                                                                                                A))
                                                                                                            (ReadThrough
                                                                                                              Q
                                                                                                              S
                                                                                                              A) ∧
                                                                                                          ∀
                                                                                                            (U :
                                                                                                              X →
                                                                                                                X →
                                                                                                                  Prop),
                                                                                                            root
                                                                                                                A
                                                                                                                U →
                                                                                                              equal
                                                                                                                  (paired
                                                                                                                    U)
                                                                                                                  (cross
                                                                                                                    A) ∧
                                                                                                                equal
                                                                                                                  (ReadThrough
                                                                                                                    Q
                                                                                                                    U
                                                                                                                    (ReadThrough
                                                                                                                      Q
                                                                                                                      S
                                                                                                                      U))
                                                                                                                  (ReadThrough
                                                                                                                    Q
                                                                                                                    (cross
                                                                                                                      S)
                                                                                                                    (cross
                                                                                                                      A))) ∧
                                                                                                  (∀
                                                                                                      (d m :
                                                                                                        X),
                                                                                                      Joint.rc_count
                                                                                                          Q e
                                                                                                          o
                                                                                                          d →
                                                                                                        Profile.IntrinsicSum
                                                                                                            Q
                                                                                                            d
                                                                                                            d
                                                                                                            m →
                                                                                                          ∀
                                                                                                            (R
                                                                                                              S :
                                                                                                              X →
                                                                                                                X →
                                                                                                                  Prop),
                                                                                                            SameViews
                                                                                                                Q
                                                                                                                S →
                                                                                                              ∀
                                                                                                                (i
                                                                                                                  j :
                                                                                                                  X),
                                                                                                                (factors
                                                                                                                    m
                                                                                                                    R
                                                                                                                    fun
                                                                                                                      U =>
                                                                                                                    ReadThrough
                                                                                                                      Q
                                                                                                                      U
                                                                                                                      (ReadThrough
                                                                                                                        Q
                                                                                                                        S
                                                                                                                        U)
                                                                                                                      i
                                                                                                                      j) ∧
                                                                                                                  ((finds
                                                                                                                        m
                                                                                                                        R
                                                                                                                        fun
                                                                                                                          U =>
                                                                                                                        ReadThrough
                                                                                                                          Q
                                                                                                                          U
                                                                                                                          (ReadThrough
                                                                                                                            Q
                                                                                                                            S
                                                                                                                            U)
                                                                                                                          i
                                                                                                                          j) ↔
                                                                                                                      finds
                                                                                                                        d
                                                                                                                        R
                                                                                                                        fun
                                                                                                                          A =>
                                                                                                                        ReadThrough
                                                                                                                          Q
                                                                                                                          (cross
                                                                                                                            S)
                                                                                                                          (cross
                                                                                                                            A)
                                                                                                                          i
                                                                                                                          j) ∧
                                                                                                                    ∀
                                                                                                                      (A :
                                                                                                                        X →
                                                                                                                          X →
                                                                                                                            Prop),
                                                                                                                      level
                                                                                                                          d
                                                                                                                          R
                                                                                                                          A →
                                                                                                                        (∃
                                                                                                                            U,
                                                                                                                            root
                                                                                                                              A
                                                                                                                              U) ∧
                                                                                                                          ∀
                                                                                                                            (U :
                                                                                                                              X →
                                                                                                                                X →
                                                                                                                                  Prop),
                                                                                                                            root
                                                                                                                                A
                                                                                                                                U →
                                                                                                                              level
                                                                                                                                  m
                                                                                                                                  R
                                                                                                                                  U ∧
                                                                                                                                (ReadThrough
                                                                                                                                    Q
                                                                                                                                    U
                                                                                                                                    (ReadThrough
                                                                                                                                      Q
                                                                                                                                      S
                                                                                                                                      U)
                                                                                                                                    i
                                                                                                                                    j ↔
                                                                                                                                  ReadThrough
                                                                                                                                    Q
                                                                                                                                    (cross
                                                                                                                                      S)
                                                                                                                                    (cross
                                                                                                                                      A)
                                                                                                                                    i
                                                                                                                                    j)) ∧
                                                                                                    (∀ (d : X)
                                                                                                        (R :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop)
                                                                                                        (i j :
                                                                                                          X),
                                                                                                        binary
                                                                                                          d R
                                                                                                          fun
                                                                                                            U =>
                                                                                                          U i
                                                                                                            j) ∧
                                                                                                      (∀
                                                                                                          (t n
                                                                                                            d
                                                                                                            m :
                                                                                                            X),
                                                                                                          Profile.IntrinsicSum
                                                                                                              Q
                                                                                                              e
                                                                                                              e
                                                                                                              t →
                                                                                                            Joint.rpow_at
                                                                                                                Q
                                                                                                                e
                                                                                                                o
                                                                                                                t
                                                                                                                n
                                                                                                                d →
                                                                                                              Profile.IntrinsicSum
                                                                                                                  Q
                                                                                                                  d
                                                                                                                  d
                                                                                                                  m →
                                                                                                                ∀
                                                                                                                  (R
                                                                                                                    U :
                                                                                                                    X →
                                                                                                                      X →
                                                                                                                        Prop),
                                                                                                                  level
                                                                                                                      m
                                                                                                                      R
                                                                                                                      U →
                                                                                                                    ∃
                                                                                                                      j,
                                                                                                                      U
                                                                                                                          e
                                                                                                                          j ∧
                                                                                                                        level
                                                                                                                            m
                                                                                                                            R
                                                                                                                            (cross
                                                                                                                              U) ∧
                                                                                                                          ¬cross
                                                                                                                                U
                                                                                                                                e
                                                                                                                                j ∧
                                                                                                                            (¬factors
                                                                                                                                  m
                                                                                                                                  R
                                                                                                                                  fun
                                                                                                                                    V =>
                                                                                                                                  V
                                                                                                                                    e
                                                                                                                                    j) ∧
                                                                                                                              (∀
                                                                                                                                  (V
                                                                                                                                    W :
                                                                                                                                    X →
                                                                                                                                      X →
                                                                                                                                        Prop),
                                                                                                                                  level
                                                                                                                                      m
                                                                                                                                      R
                                                                                                                                      V →
                                                                                                                                    level
                                                                                                                                        m
                                                                                                                                        R
                                                                                                                                        W →
                                                                                                                                      (same
                                                                                                                                          m
                                                                                                                                          (fun
                                                                                                                                              A =>
                                                                                                                                            A
                                                                                                                                              e
                                                                                                                                              j)
                                                                                                                                          V
                                                                                                                                          W ↔
                                                                                                                                        equal
                                                                                                                                          V
                                                                                                                                          W)) ∧
                                                                                                                                ∀
                                                                                                                                  (V
                                                                                                                                    W :
                                                                                                                                    X →
                                                                                                                                      X →
                                                                                                                                        Prop),
                                                                                                                                  level
                                                                                                                                      m
                                                                                                                                      R
                                                                                                                                      V →
                                                                                                                                    level
                                                                                                                                        m
                                                                                                                                        R
                                                                                                                                        W →
                                                                                                                                      ¬equal
                                                                                                                                            V
                                                                                                                                            W →
                                                                                                                                        ∃
                                                                                                                                          A,
                                                                                                                                          level
                                                                                                                                              m
                                                                                                                                              Q
                                                                                                                                              A ∧
                                                                                                                                            ¬(ReadThrough
                                                                                                                                                  Q
                                                                                                                                                  A
                                                                                                                                                  V
                                                                                                                                                  e
                                                                                                                                                  j ↔
                                                                                                                                                ReadThrough
                                                                                                                                                  Q
                                                                                                                                                  A
                                                                                                                                                  W
                                                                                                                                                  e
                                                                                                                                                  j)) ∧
                                                                                                        ∀
                                                                                                          (t n
                                                                                                            l
                                                                                                            d
                                                                                                            m :
                                                                                                            X),
                                                                                                          Profile.IntrinsicSum
                                                                                                              Q
                                                                                                              e
                                                                                                              e
                                                                                                              t →
                                                                                                            Joint.rpow_at
                                                                                                                Q
                                                                                                                e
                                                                                                                o
                                                                                                                t
                                                                                                                n
                                                                                                                d →
                                                                                                              Profile.IntrinsicSum
                                                                                                                  Q
                                                                                                                  n
                                                                                                                  e
                                                                                                                  l →
                                                                                                                Profile.IntrinsicSum
                                                                                                                    Q
                                                                                                                    d
                                                                                                                    d
                                                                                                                    m →
                                                                                                                  ∀
                                                                                                                    (R
                                                                                                                      S :
                                                                                                                      X →
                                                                                                                        X →
                                                                                                                          Prop),
                                                                                                                    SameViews
                                                                                                                        Q
                                                                                                                        S →
                                                                                                                      ∀
                                                                                                                        (U :
                                                                                                                          X →
                                                                                                                            X →
                                                                                                                              Prop),
                                                                                                                        level
                                                                                                                            m
                                                                                                                            R
                                                                                                                            U →
                                                                                                                          ∃
                                                                                                                            j,
                                                                                                                            ask
                                                                                                                                S
                                                                                                                                j
                                                                                                                                U ∧
                                                                                                                              binary
                                                                                                                                  m
                                                                                                                                  R
                                                                                                                                  (ask
                                                                                                                                    S
                                                                                                                                    j) ∧
                                                                                                                                ∃
                                                                                                                                  k
                                                                                                                                  h,
                                                                                                                                  cut
                                                                                                                                    t
                                                                                                                                    l
                                                                                                                                    m
                                                                                                                                    R
                                                                                                                                    (ask
                                                                                                                                      S
                                                                                                                                      j)
                                                                                                                                    n
                                                                                                                                    k
                                                                                                                                    d
                                                                                                                                    h
                                                                                                                                    (lower
                                                                                                                                      (ask
                                                                                                                                        S
                                                                                                                                        j))) ∧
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
                                                                        ∃ z,
                                                                          Q z s ∧ ¬∀ (i : X), R x i ↔ Q z i) ∧
                                                                  ∀ (s t : X),
                                                                    R x s →
                                                                      R x t →
                                                                        ¬LocalBook.SameRow
                                                                              Q s t →
                                                                          (∀ (z : X),
                                                                              (∀ (i : X), R x i ↔ Q z i) ↔
                                                                                Q s z ∧ Q t z) ∧
                                                                            (∀ (S : X → X → Prop),
                                                                                SameViews
                                                                                    Q S →
                                                                                  ∀ (i : X),
                                                                                    ReadThrough
                                                                                        Q R S x i ↔
                                                                                      ∃ z,
                                                                                        Q s z ∧
                                                                                          Q t z ∧ S z i) ∧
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
                                                                                          (∀ (i : X),
                                                                                              R x i ↔ Q v i) ∧
                                                                                            ∀
                                                                                              (S :
                                                                                                X → X → Prop),
                                                                                              SameViews
                                                                                                  Q S →
                                                                                                ∀ (i : X),
                                                                                                  ReadThrough
                                                                                                      Q R S x
                                                                                                      i ↔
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
                                                                      (∀ (a : X), R x a ↔ Q y a) ↔
                                                                        ∀ (a : X), T y a ↔ Q x a) ∧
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
                                                            Profile.IntrinsicSum
                                                                Q e n o ∧
                                                              (∃ i, Q n i) ∧ ¬∃ t, Q e t ∧ Q n t) ∧
                                                          (∃ x,
                                                              Q e x ∧
                                                                ¬LocalBook.SameRow
                                                                      Q e x ∧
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
                                                                  ¬LocalBook.SameRow
                                                                      Q t u;
                result ∧
                  Joint.hs_member
                    K L result
```

## Closed model `complexity_model`

- **Outer binders**  none
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `ActiveLink`, `complexity_return`, `polar_closed`, `polar_recover`, `Joint.hs_member`, `Contact.Agree`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `ReadThrough`, `SameViews`, `Joint.ac_recip`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.hs_unit`, `Joint.rax_solution`, `Joint.rc_count`, `Joint.ro_less`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.rpow_at`, `State.Links`, `Profile.TableSelected`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`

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
                          (have root := fun R T =>
                              SameViews
                                  Q T ∧
                                ∀ (i j : X),
                                  ReadThrough
                                      Q T T i j ↔
                                    R i j;
                            (∀ (R : X → X → Prop),
                                SameViews
                                    Q R →
                                  (∃ S T,
                                      root R S ∧
                                        root R T ∧
                                          (¬∀ (i j : X), S i j ↔ T i j) ∧
                                            ∀ (U : X → X → Prop),
                                              root R U →
                                                (∀ (i j : X), S i j ↔ U i j) ∨ ∀ (i j : X), T i j ↔ U i j) ∧
                                    ∀ (S T : X → X → Prop),
                                      root R S →
                                        root R T →
                                          ((∀ (i j : X),
                                                ReadThrough
                                                    Q S T i j ↔
                                                  R i j) ↔
                                              ∀ (i j : X), S i j ↔ T i j) ∧
                                            ((∀ (i j : X),
                                                ReadThrough
                                                    Q S T i j ↔
                                                  ReadThrough
                                                    Q R
                                                    (State.Links
                                                      K)
                                                    i j) ↔
                                              ¬∀ (i j : X), S i j ↔ T i j)) ∧
                              ¬∃ F,
                                  (∀ (R : X → X → Prop),
                                      SameViews
                                          Q R →
                                        root R (F R)) ∧
                                    ∀ (R S T : X → X → Prop),
                                      SameViews
                                          Q R →
                                        SameViews
                                            Q S →
                                          SameViews
                                              Q T →
                                            (∀ (i j : X),
                                                ReadThrough
                                                    Q R S i j ↔
                                                  T i j) →
                                              ∀ (i j : X),
                                                ReadThrough
                                                    Q (F R) (F S) i j ↔
                                                  F T i j) ∧
                            (∃ t,
                                Profile.IntrinsicSum Q e e t ∧
                                  have stage := fun d x T =>
                                    SameViews
                                        Q T ∧
                                      ∃ a,
                                        (∀ (i : X), T e i ↔ Q a i) ∧
                                          Joint.rpow_at
                                            Q e o a d x;
                                  have returns := fun x T =>
                                    (SameViews
                                          Q T ∨
                                        ∀ (i j : X), ¬T i j) ∧
                                      ∀ (S : X → X → Prop),
                                        SameViews
                                            Q S →
                                          ∀ (i : X),
                                            Contact.A Q e i →
                                              (S x i ↔
                                                ReadThrough
                                                  Q T
                                                  (ReadThrough
                                                    Q S T)
                                                  e i);
                                  (∀ (x : X) (T : X → X → Prop),
                                      stage e x T ↔
                                        SameViews
                                            Q T ∧
                                          ∀ (i : X), T e i ↔ Q x i) ∧
                                    (∀ (x : X),
                                        Contact.A Q e x →
                                          ¬Concise.NativeIncidencePlane.Origin Q x →
                                            ∀ (T : X → X → Prop), stage t x T ↔ returns x T) ∧
                                      (∀ (d m : X),
                                          Joint.rc_count
                                              Q e o d →
                                            Profile.IntrinsicSum Q d
                                                d m →
                                              ∀ (x : X) (T : X → X → Prop),
                                                stage m x T ↔
                                                  SameViews
                                                      Q T ∧
                                                    stage d x
                                                      (ReadThrough
                                                        Q T T)) ∧
                                        (∀ (d m : X),
                                            Joint.rc_count
                                                Q e o d →
                                              Profile.IntrinsicSum Q
                                                  d d m →
                                                ∀ (x : X) (R : X → X → Prop),
                                                  stage d x R ↔
                                                    ∃ T,
                                                      stage m x T ∧
                                                        ∀ (i j : X),
                                                          ReadThrough
                                                              Q T T i j ↔
                                                            R i j) ∧
                                          Joint.rc_count
                                              Q e o o ∧
                                            ∀ (n : X),
                                              Joint.rc_count
                                                  Q e o n →
                                                ∃ d,
                                                  Joint.rpow_at
                                                      Q e o t n d ∧
                                                    Joint.rc_count
                                                        Q e o d ∧
                                                      ¬LocalBook.SameRow Q d
                                                            o ∧
                                                        (∀ (m : X),
                                                            Joint.rpow_at
                                                                Q e o t n m →
                                                              LocalBook.SameRow
                                                                Q m d) ∧
                                                          (∃ j m,
                                                              Profile.IntrinsicSum
                                                                  Q n e j ∧
                                                                Joint.rc_count
                                                                    Q e o j ∧
                                                                  Joint.ro_less
                                                                      Q e o n j ∧
                                                                    Joint.rpow_at
                                                                        Q e o t j m ∧
                                                                      Profile.IntrinsicSum
                                                                          Q d d m ∧
                                                                        Joint.ro_less
                                                                          Q e o d m) ∧
                                                            (∀ (a b x y p q u v : X),
                                                                OrbitPlane.Aligned
                                                                    Q e a →
                                                                  OrbitPlane.Aligned
                                                                      Q e b →
                                                                    Joint.rpow_at
                                                                        Q e o a d x →
                                                                      Joint.rpow_at
                                                                          Q e o b d y →
                                                                        Joint.ap_value
                                                                            Q e o a a p →
                                                                          Joint.ap_value
                                                                              Q e o b b q →
                                                                            Joint.ap_value
                                                                                Q e o x x u →
                                                                              Joint.ap_value
                                                                                  Q e o y y v →
                                                                                (LocalBook.SameRow
                                                                                    Q p q ↔
                                                                                  LocalBook.SameRow
                                                                                    Q u v)) ∧
                                                              (∀ (a x : X),
                                                                  OrbitPlane.Aligned
                                                                      Q e a →
                                                                    Joint.rpow_at
                                                                        Q e o a d x →
                                                                      (Q a a ↔ Q x x)) ∧
                                                                ∀ (x : X),
                                                                  Contact.A Q e x →
                                                                    ¬Concise.NativeIncidencePlane.Origin Q x →
                                                                      (∃ T, stage d x T) ∧
                                                                        ∃ I,
                                                                          (∀ (i : X),
                                                                              Joint.rc_count
                                                                                  Q e o i →
                                                                                Joint.ro_less
                                                                                    Q e o i d →
                                                                                  ∃ T, I i T) ∧
                                                                            (∀ (T : X → X → Prop),
                                                                                stage d x T ↔ ∃ i, I i T) ∧
                                                                              ∀ (i : X) (T : X → X → Prop),
                                                                                I i T →
                                                                                  Joint.rc_count
                                                                                      Q e o i ∧
                                                                                    Joint.ro_less
                                                                                        Q e o i d ∧
                                                                                      ∀ (j : X)
                                                                                        (U : X → X → Prop),
                                                                                        I j U →
                                                                                          (LocalBook.SameRow
                                                                                              Q i j ↔
                                                                                            ∀ (s t : X),
                                                                                              T s t ↔
                                                                                                U s t)) ∧
                              (have J := fun x u =>
                                  ∃ a b c d r s,
                                    Joint.am_star
                                        Q e o a c ∧
                                      Joint.am_star
                                          Q e o b d ∧
                                        Joint.am_mul
                                            Q e o b f r ∧
                                          Profile.IntrinsicSum Q a r
                                              x ∧
                                            Joint.am_mul
                                                Q e o d f s ∧
                                              Profile.IntrinsicSum Q
                                                c s u;
                                J e e ∧
                                  J o o ∧
                                    J f f ∧
                                      (∀ (x : X), ∃ u, J x u) ∧
                                        (∀ (x u : X), J x u → J u x) ∧
                                          (∀ (a : X),
                                              OrbitPlane.Aligned
                                                  Q e a →
                                                ∀ (b : X),
                                                  J a b ↔
                                                    Joint.am_star
                                                      Q e o a b) ∧
                                            ∀ (x y u v : X),
                                              J x u →
                                                J y v →
                                                  (LocalBook.SameRow Q x y ↔
                                                      LocalBook.SameRow Q u
                                                        v) ∧
                                                    (Q x y ↔ Q u v) ∧
                                                      (∀ (z : X), K x y z ↔ K v u z) ∧
                                                        (∀ (z : X), L x y z ↔ L v u z) ∧
                                                          ∀ (R : X → X → Prop),
                                                            SameViews
                                                                Q R →
                                                              (R x y ↔ R v u)) ∧
                                (have stage := fun d x T =>
                                    SameViews
                                        Q T ∧
                                      ∃ a,
                                        (∀ (i : X), T e i ↔ Q a i) ∧
                                          Joint.rpow_at
                                            Q e o a d x;
                                  have root := fun R T =>
                                    SameViews
                                        Q T ∧
                                      ∀ (i j : X),
                                        ReadThrough
                                            Q T T i j ↔
                                          R i j;
                                  have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                                  have hit := fun T => ∃ z, T z z;
                                  have closed := fun C =>
                                    ∀ (R : X → X → Prop),
                                      C R →
                                        SameViews
                                            Q R ∧
                                          fixed R ∧ ∃ T, C T ∧ root R T;
                                  have Dg := fun R =>
                                    SameViews
                                        Q R ∧
                                      hit R;
                                  have separates := fun R =>
                                    ∃ A,
                                      (∀ (T U : X → X → Prop), (∀ (i j : X), T i j ↔ U j i) → (A T ↔ A U)) ∧
                                        ∃ T,
                                          root R T ∧
                                            A T ∧
                                              ∀ (U : X → X → Prop),
                                                root R U → A U → ∀ (i j : X), T i j ↔ U i j;
                                  ((∀ (d x : X) (T : X → X → Prop),
                                        stage d x T →
                                          ∀ (y : X),
                                            (stage d y fun i j => T j i) ↔
                                              Joint.am_star
                                                Q e o x y) ∧
                                      ∀ (R : X → X → Prop),
                                        SameViews
                                            Q R →
                                          ∃ x,
                                            (∀ (i : X), R e i ↔ Q x i) ∧
                                              (fixed R ↔
                                                  Joint.am_star
                                                    Q e o x x) ∧
                                                (hit R ↔
                                                    Joint.ro_real_square
                                                      Q e o x) ∧
                                                  ∀ (t : X),
                                                    Profile.IntrinsicSum
                                                        Q e e t →
                                                      ∀ (n : X),
                                                        Joint.rc_count
                                                            Q e o n →
                                                          ∃ j m,
                                                            Profile.IntrinsicSum
                                                                Q n e j ∧
                                                              Joint.rpow_at
                                                                  Q e o t j m ∧
                                                                (∃ T, stage m x T) ∧
                                                                  (∀ (T : X → X → Prop),
                                                                      stage m x T →
                                                                        ((stage m x fun i k => T k i) ↔
                                                                          fixed R)) ∧
                                                                    ((∃ T, stage m x T ∧ fixed T) ↔ hit R) ∧
                                                                      (fixed R →
                                                                          ((∃ A,
                                                                              (∀ (T U : X → X → Prop),
                                                                                  (∀ (i k : X),
                                                                                      T i k ↔ U k i) →
                                                                                    (A T ↔ A U)) ∧
                                                                                ∃ T,
                                                                                  stage m x T ∧
                                                                                    A T ∧
                                                                                      ∀ (U : X → X → Prop),
                                                                                        stage m x U →
                                                                                          A U →
                                                                                            ∀ (i k : X),
                                                                                              T i k ↔ U i k) ↔
                                                                            hit R)) ∧
                                                                        (hit R →
                                                                          ∃ S T,
                                                                            stage m x S ∧
                                                                              stage m x T ∧
                                                                                fixed S ∧
                                                                                  fixed T ∧
                                                                                    hit S ∧
                                                                                      ¬hit T ∧
                                                                                        (¬∀ (i j : X),
                                                                                              S i j ↔ T i j) ∧
                                                                                          ∀
                                                                                            (V :
                                                                                              X → X → Prop),
                                                                                            stage m x V →
                                                                                              (fixed V ↔
                                                                                                  (∀
                                                                                                      (i j :
                                                                                                        X),
                                                                                                      S i j ↔
                                                                                                        V i
                                                                                                          j) ∨
                                                                                                    ∀
                                                                                                      (i j :
                                                                                                        X),
                                                                                                      T i j ↔
                                                                                                        V i
                                                                                                          j) ∧
                                                                                                (hit V ↔
                                                                                                  ∀ (i j : X),
                                                                                                    S i j ↔
                                                                                                      V i
                                                                                                        j))) ∧
                                    (Dg Q ∧
                                        closed Dg ∧
                                          (∀ (R : X → X → Prop), Dg R ↔ ∃ C, closed C ∧ C R) ∧
                                            (∀ (R : X → X → Prop),
                                                SameViews
                                                    Q R →
                                                  ∀ (T : X → X → Prop), root R T → (fixed T ↔ hit R)) ∧
                                              ∀ (R : X → X → Prop),
                                                Dg R →
                                                  ∃ T,
                                                    Dg T ∧
                                                      root R T ∧
                                                        (∀ (U : X → X → Prop),
                                                            root R U → (hit U ↔ ∀ (i j : X), T i j ↔ U i j)) ∧
                                                          ∀ (C : (X → X → Prop) → Prop),
                                                            closed C →
                                                              C R →
                                                                ∃ U,
                                                                  C U ∧
                                                                    root R U ∧ ∀ (i j : X), T i j ↔ U i j) ∧
                                      (∀ (t : X),
                                          Profile.IntrinsicSum Q e e
                                              t →
                                            ∀ (R : X → X → Prop),
                                              Dg R →
                                                ∃ x,
                                                  (∀ (i : X), R e i ↔ Q x i) ∧
                                                    have reached := fun T =>
                                                      hit T ∧
                                                        ∃ n d,
                                                          Joint.rpow_at
                                                              Q e o t n d ∧
                                                            stage d x T;
                                                    reached R ∧
                                                      closed reached ∧
                                                        (∀ (n : X),
                                                            Joint.rc_count
                                                                Q e o n →
                                                              ∃ d T,
                                                                Joint.rpow_at
                                                                    Q e o t n d ∧
                                                                  reached T ∧
                                                                    stage d x T ∧
                                                                      ∀ (U : X → X → Prop),
                                                                        stage d x U →
                                                                          (hit U ↔
                                                                            ∀ (i j : X), T i j ↔ U i j)) ∧
                                                          ∀ (C : (X → X → Prop) → Prop),
                                                            closed C →
                                                              C R →
                                                                ∀ (T : X → X → Prop),
                                                                  reached T →
                                                                    ∃ U, C U ∧ ∀ (i j : X), T i j ↔ U i j) ∧
                                        (∀ (R S : X → X → Prop),
                                            Dg R →
                                              Dg S →
                                                Dg
                                                    (ReadThrough
                                                      Q R S) ∧
                                                  ∀ (A B : X → X → Prop),
                                                    root R A →
                                                      root S B →
                                                        hit A →
                                                          hit B →
                                                            Dg
                                                                (ReadThrough
                                                                  Q A B) ∧
                                                              root
                                                                  (ReadThrough
                                                                    Q R S)
                                                                  (ReadThrough
                                                                    Q A B) ∧
                                                                ∀ (U : X → X → Prop),
                                                                  root
                                                                      (ReadThrough
                                                                        Q R S)
                                                                      U →
                                                                    (hit U ↔
                                                                      ∀ (i j : X),
                                                                        ReadThrough
                                                                            Q A B i j ↔
                                                                          U i j)) ∧
                                          (∀ (R : X → X → Prop),
                                              SameViews
                                                  Q R →
                                                fixed R →
                                                  (separates R ↔ hit R) ∧
                                                    ∀ (T : X → X → Prop),
                                                      root R T →
                                                        (root R fun i j => T j i) ∧ (fixed T ↔ hit R)) ∧
                                            fixed
                                                (State.Links
                                                  L) ∧
                                              hit
                                                  (State.Links
                                                    L) ∧
                                                separates
                                                    (State.Links
                                                      L) ∧
                                                  fixed
                                                      (State.Links
                                                        K) ∧
                                                    ¬hit
                                                          (State.Links
                                                            K) ∧
                                                      ¬separates
                                                            (State.Links
                                                              K) ∧
                                                        (∃ T,
                                                            root
                                                              (State.Links
                                                                K)
                                                              T) ∧
                                                          (∀ (T : X → X → Prop),
                                                              SameViews
                                                                  Q T →
                                                                have H := fun x y => ∀ (i : X), T x i ↔ Q y i;
                                                                (root
                                                                      (State.Links
                                                                        K)
                                                                      T ↔
                                                                    Profile.TableSelected
                                                                      K H) ∧
                                                                  (root
                                                                      (State.Links
                                                                        K)
                                                                      T ↔
                                                                    Profile.TableSelected
                                                                      L H)) ∧
                                                            ∀ (T : X → X → Prop),
                                                              root
                                                                  (State.Links
                                                                    K)
                                                                  T →
                                                                (root
                                                                    (State.Links
                                                                      K)
                                                                    fun i j => T j i) ∧
                                                                  (∃ i, T e i ∧ ¬T i e) ∧
                                                                    ∀ (U : X → X → Prop),
                                                                      root
                                                                          (State.Links
                                                                            K)
                                                                          U →
                                                                        (∀ (i j : X), T i j ↔ U i j) ∨
                                                                          ∀ (i j : X), T j i ↔ U i j) ∧
                                  (have root := fun R T =>
                                      SameViews
                                          Q T ∧
                                        ∀ (i j : X),
                                          ReadThrough
                                              Q T T i j ↔
                                            R i j;
                                    have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                                    have hit := fun T => ∃ z, T z z;
                                    have good := fun U => fixed U → hit U;
                                    have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
                                    have compute := fun i x a =>
                                      ∃ b r y,
                                        Joint.ap_value
                                            Q e o x x b ∧
                                          Joint.ro_positive
                                              Q e o r ∧
                                            Joint.am_mul
                                                Q e o r r b ∧
                                              Profile.IntrinsicSum Q
                                                  x r y ∧
                                                ((LocalBook.SameRow Q y o ∧
                                                    ∃ s,
                                                      Joint.ro_positive
                                                          Q e o s ∧
                                                        Joint.am_mul
                                                            Q e o s s r ∧
                                                          Joint.am_mul
                                                            Q e o i s a) ∨
                                                  ¬LocalBook.SameRow Q y o ∧
                                                    ∃ z p d,
                                                      Joint.am_star
                                                          Q e o y z ∧
                                                        Profile.IntrinsicSum
                                                            Q y z p ∧
                                                          Joint.ro_positive
                                                              Q e o d ∧
                                                            Joint.am_mul
                                                                Q e o d d p ∧
                                                              Joint.am_mul
                                                                Q e o a d y);
                                    have run := fun i R u v =>
                                      ∃ x a z,
                                        row R x ∧
                                          compute i x a ∧
                                            Joint.am_mul
                                                Q e o a u z ∧
                                              Q z v;
                                    have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
                                    have next := run o;
                                    have safe := fun R =>
                                      SameViews
                                          Q R ∧
                                        good R;
                                    have stage := fun d x T =>
                                      SameViews
                                          Q T ∧
                                        ∃ a,
                                          row T a ∧
                                            Joint.rpow_at
                                              Q e o a d x;
                                    have trace := fun F n =>
                                      ∀ (R : X → X → Prop) (C : X → (X → X → Prop) → Prop),
                                        (∀ (j : X),
                                            LocalBook.SameRow Q j o → C j R) →
                                          (∀ (j k : X) (U : X → X → Prop),
                                              Joint.rc_count
                                                  Q e o j →
                                                Profile.IntrinsicSum
                                                    Q j e k →
                                                  C j U → C k (next U)) →
                                            C n (F R);
                                    (∀ (R T : X → X → Prop),
                                        SameViews
                                            Q R →
                                          root R T →
                                            ∀ (x a : X),
                                              row R x →
                                                row T a →
                                                  ∀ (b r y : X),
                                                    Joint.ap_value
                                                        Q e o x x b →
                                                      Joint.ro_positive
                                                          Q e o r →
                                                        Joint.am_mul
                                                            Q e o r r b →
                                                          Profile.IntrinsicSum
                                                              Q x r y →
                                                            Joint.ap_value
                                                                Q e o a a r ∧
                                                              (¬LocalBook.SameRow
                                                                      Q y o ↔
                                                                  good R) ∧
                                                                ∀ (z p : X),
                                                                  Joint.am_star
                                                                      Q e o y z →
                                                                    Profile.IntrinsicSum
                                                                        Q y z p →
                                                                      (∃ q,
                                                                          Joint.am_mul
                                                                              Q e o y y q ∧
                                                                            Joint.am_mul
                                                                              Q e o x p q) ∧
                                                                        (∃ c,
                                                                            Joint.ap_value
                                                                                Q e o y y c ∧
                                                                              Joint.am_mul
                                                                                Q e o p r c) ∧
                                                                          (¬LocalBook.SameRow
                                                                                Q y o →
                                                                            Joint.ro_positive
                                                                              Q e o p)) ∧
                                      ((∀ (x : X),
                                            Joint.ro_positive
                                                Q e o x ↔
                                              ∃ R,
                                                SameViews
                                                    Q R ∧
                                                  hit R ∧ row R x) ∧
                                          ∀ (x a : X),
                                            Joint.ro_positive
                                                  Q e o a ∧
                                                Joint.am_mul
                                                  Q e o a a x ↔
                                              ∃ R T,
                                                SameViews
                                                    Q R ∧
                                                  hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a) ∧
                                        (∀ (I : X → X → Prop),
                                            root
                                                (State.Links
                                                  K)
                                                I →
                                              ∀ (R : X → X → Prop),
                                                SameViews
                                                    Q R →
                                                  root R (build I R) ∧
                                                    good (build I R) ∧
                                                      (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
                                                        ∀ (i x a : X),
                                                          row I i →
                                                            row R x → compute i x a → row (build I R) a) ∧
                                          (∀ (I : X → X → Prop),
                                              root
                                                  (State.Links
                                                    K)
                                                  I →
                                                ∀ (u v : X),
                                                  build I
                                                      (State.Links
                                                        K)
                                                      u v ↔
                                                    I u v) ∧
                                            (∀ (I J : X → X → Prop),
                                                root
                                                    (State.Links
                                                      K)
                                                    I →
                                                  root
                                                      (State.Links
                                                        K)
                                                      J →
                                                    ∀ (R S : X → X → Prop),
                                                      SameViews
                                                          Q R →
                                                        SameViews
                                                            Q S →
                                                          (∀ (u v : X), R u v ↔ S u v) →
                                                            ((∀ (u v : X), build I R u v ↔ build J S u v) ↔
                                                              (∀ (u v : X), I u v ↔ J u v) ∨ good R)) ∧
                                              (∀ (R : X → X → Prop),
                                                  SameViews
                                                      Q R →
                                                    (∀ (u v : X),
                                                        next R u v ↔
                                                          ∀ (I : X → X → Prop),
                                                            root
                                                                (State.Links
                                                                  K)
                                                                I →
                                                              build I R u v) ∧
                                                      (good R ↔ ∃ i, next R e i) ∧
                                                        (¬good R → ∀ (u v : X), ¬next R u v)) ∧
                                                ((∀ (R : X → X → Prop),
                                                      safe R → root R (next R) ∧ good (next R)) ∧
                                                    ∀ (R S : X → X → Prop),
                                                      safe R →
                                                        safe S →
                                                          ((∀ (u v : X), next R u v ↔ next S u v) ↔
                                                            ∀ (u v : X), R u v ↔ S u v)) ∧
                                                  ∀ (t : X),
                                                    Profile.IntrinsicSum
                                                        Q e e t →
                                                      ∀ (n : X),
                                                        Joint.rc_count
                                                            Q e o n →
                                                          ∃ j m,
                                                            Profile.IntrinsicSum
                                                                Q n e j ∧
                                                              Joint.rpow_at
                                                                  Q e o t j m ∧
                                                                ∃ F,
                                                                  trace F n ∧
                                                                    (∀ (I : X → X → Prop),
                                                                        root
                                                                            (State.Links
                                                                              K)
                                                                            I →
                                                                          ∀ (R : X → X → Prop),
                                                                            SameViews
                                                                                Q R →
                                                                              safe (F (build I R)) ∧
                                                                                ∀ (x : X),
                                                                                  row R x →
                                                                                    stage m x
                                                                                      (F (build I R))) ∧
                                                                      ∀ (I J : X → X → Prop),
                                                                        root
                                                                            (State.Links
                                                                              K)
                                                                            I →
                                                                          root
                                                                              (State.Links
                                                                                K)
                                                                              J →
                                                                            ∀ (R S : X → X → Prop),
                                                                              SameViews
                                                                                  Q R →
                                                                                SameViews
                                                                                    Q S →
                                                                                  (∀ (u v : X),
                                                                                      R u v ↔ S u v) →
                                                                                    ((∀ (u v : X),
                                                                                        F (build I R) u v ↔
                                                                                          F (build J S) u v) ↔
                                                                                      (∀ (u v : X),
                                                                                          I u v ↔ J u v) ∨
                                                                                        good R)) ∧
                                    (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                      have flip := fun A i j => A j i;
                                      have diag := fun A =>
                                        ReadThrough
                                          Q A (flip A);
                                      have pos := fun A =>
                                        SameViews
                                            Q A ∧
                                          ∃ z, A z z;
                                      have root := fun A B =>
                                        SameViews
                                            Q B ∧
                                          equal
                                            (ReadThrough
                                              Q B B)
                                            A;
                                      have respects := fun F =>
                                        (∀ (R : X → X → Prop),
                                            SameViews
                                                Q R →
                                              pos (F R)) ∧
                                          (∀ (R S : X → X → Prop),
                                              SameViews
                                                  Q R →
                                                SameViews
                                                    Q S →
                                                  equal R S → equal (F R) (F S)) ∧
                                            ∀ (R S : X → X → Prop),
                                              SameViews
                                                  Q R →
                                                SameViews
                                                    Q S →
                                                  equal
                                                    (ReadThrough
                                                      Q (F R) (F S))
                                                    (F
                                                      (ReadThrough
                                                        Q R S));
                                      have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
                                      have stage := fun d x T =>
                                        SameViews
                                            Q T ∧
                                          ∃ a,
                                            move T e a ∧
                                              Joint.rpow_at
                                                Q e o a d x;
                                      have level := fun d R T =>
                                        SameViews
                                            Q R ∧
                                          ∃ x, move R e x ∧ stage d x T;
                                      have carries := fun A B =>
                                        ∀ (x y u v p q : X),
                                          move A x u →
                                            move A y v →
                                              Joint.ap_value
                                                  Q e o x y p →
                                                Joint.ap_value
                                                    Q e o u v q →
                                                  move B p q;
                                      have edge := fun R S A =>
                                        SameViews
                                            Q A ∧
                                          equal
                                            (ReadThrough
                                              Q R A)
                                            S;
                                      (∀ (R : X → X → Prop),
                                          SameViews
                                              Q R →
                                            pos (diag R) ∧
                                              SameViews
                                                  Q (flip R) ∧
                                                equal (diag R) (diag (flip R)) ∧
                                                  (∀ (x : X),
                                                      move R e x →
                                                        ∀ (p : X),
                                                          move (diag R) e p ↔
                                                            Joint.ap_value
                                                              Q e o x x p) ∧
                                                    ∀ (S : X → X → Prop),
                                                      SameViews
                                                          Q S →
                                                        (carries R S ↔ equal (diag R) S)) ∧
                                        (respects diag ∧
                                            equal (diag Q) Q ∧
                                              (∀ (R : X → X → Prop),
                                                  pos R →
                                                    equal (diag R)
                                                      (ReadThrough
                                                        Q R R)) ∧
                                                (∀ (R : X → X → Prop),
                                                    pos R ↔
                                                      ∃ T,
                                                        SameViews
                                                            Q T ∧
                                                          equal (diag T) R) ∧
                                                  ∀ (R T : X → X → Prop),
                                                    SameViews
                                                        Q R →
                                                      root R T → root (diag R) (diag T)) ∧
                                          (∀ (R : X → X → Prop),
                                              SameViews
                                                  Q R →
                                                pos (magnitude R) ∧
                                                  root (diag R) (magnitude R) ∧
                                                    (∀ (T : X → X → Prop),
                                                        root R T → equal (diag T) (magnitude R)) ∧
                                                      (∀ (U : X → X → Prop),
                                                          root (diag R) U →
                                                            ((∃ z, U z z) ↔ equal (magnitude R) U)) ∧
                                                        ((∃ z, R z z) ↔ equal (magnitude R) R)) ∧
                                            (respects magnitude ∧
                                                (∀ (R S : X → X → Prop),
                                                    SameViews
                                                        Q R →
                                                      SameViews
                                                          Q S →
                                                        (equal (magnitude R) (magnitude S) ↔
                                                          equal (diag R) (diag S))) ∧
                                                  ∀ (R : X → X → Prop),
                                                    SameViews
                                                        Q R →
                                                      equal (magnitude R) (magnitude (flip R))) ∧
                                              (∀ (F : (X → X → Prop) → X → X → Prop),
                                                  respects F →
                                                    ((∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            equal (F R) (F (flip R))) ↔
                                                        ∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            equal (F R) (F (magnitude R))) ∧
                                                      ((∀ (R : X → X → Prop),
                                                          SameViews
                                                              Q R →
                                                            equal (F R) (magnitude R)) ↔
                                                        (∀ (R : X → X → Prop),
                                                            SameViews
                                                                Q R →
                                                              equal (F R) (F (flip R))) ∧
                                                          ∀ (R : X → X → Prop), pos R → equal (F R) R)) ∧
                                                (∀ (F : (X → X → Prop) → X → X → Prop),
                                                    respects F →
                                                      ∀ (d : X) (R T : X → X → Prop),
                                                        level d R T → level d (F R) (F T)) ∧
                                                  (∀ (t n d : X),
                                                      Profile.IntrinsicSum
                                                          Q e e t →
                                                        Joint.rpow_at
                                                            Q e o t n d →
                                                          ∀ (R T U : X → X → Prop),
                                                            level d R T →
                                                              level d R U → pos T → pos U → equal T U) ∧
                                                    (∀ (t n d m : X),
                                                        Profile.IntrinsicSum
                                                            Q e e t →
                                                          Joint.rpow_at
                                                              Q e o t n d →
                                                            Profile.IntrinsicSum
                                                                Q d d m →
                                                              ∀ (R : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  (∃ T, level m R T) ∧
                                                                    (∀ (T : X → X → Prop),
                                                                        level m R T →
                                                                          ∀ (U : X → X → Prop),
                                                                            pos U ∧ level d (magnitude R) U ↔
                                                                              equal (diag T) U) ∧
                                                                      (pos R →
                                                                        ∀ (U : X → X → Prop),
                                                                          pos U ∧ level d R U ↔
                                                                            ∃ T,
                                                                              level m R T ∧
                                                                                equal (diag T) U)) ∧
                                                      ((∀ (R S : X → X → Prop),
                                                            SameViews
                                                                Q R →
                                                              SameViews
                                                                  Q S →
                                                                ∃ A,
                                                                  edge R S A ∧
                                                                    ∀ (B : X → X → Prop),
                                                                      edge R S B ↔ equal A B) ∧
                                                          (∀ (R S T A B : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                edge R S A →
                                                                  edge S T B →
                                                                    edge R T
                                                                      (ReadThrough
                                                                        Q A B)) ∧
                                                            (∀ (R S A B : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  edge R S A →
                                                                    edge S R B →
                                                                      equal
                                                                          (ReadThrough
                                                                            Q A B)
                                                                          Q ∧
                                                                        equal
                                                                          (ReadThrough
                                                                            Q B A)
                                                                          Q) ∧
                                                              ∀ (R T : X → X → Prop),
                                                                SameViews
                                                                    Q R →
                                                                  root R T →
                                                                    ∀ (A : X → X → Prop),
                                                                      edge T R A ↔ equal T A) ∧
                                                        (∀ (F : (X → X → Prop) → X → X → Prop),
                                                            respects F →
                                                              (∀ (R S A : X → X → Prop),
                                                                  SameViews
                                                                      Q R →
                                                                    edge R S A → edge (F R) (F S) (F A)) ∧
                                                                (∀ (R S U V A B : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      SameViews
                                                                          Q U →
                                                                        edge R S A →
                                                                          edge U V B →
                                                                            equal (F R) (F U) →
                                                                              (equal (F S) (F V) ↔
                                                                                equal (F A) (F B))) ∧
                                                                  ∀ (R S A B : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      edge R S A →
                                                                        edge S R B →
                                                                          equal
                                                                              (ReadThrough
                                                                                Q (F A) (F B))
                                                                              Q ∧
                                                                            equal
                                                                              (ReadThrough
                                                                                Q (F B) (F A))
                                                                              Q) ∧
                                                          (∀ (F : (X → X → Prop) → X → X → Prop),
                                                              respects F →
                                                                ∀ (t n d : X),
                                                                  Profile.IntrinsicSum
                                                                      Q e e t →
                                                                    Joint.rpow_at
                                                                        Q e o t n d →
                                                                      ∀ (R S T U : X → X → Prop),
                                                                        level d R T →
                                                                          level d S U →
                                                                            (equal (F R) (F S) ↔
                                                                                equal (F T) (F U)) ∧
                                                                              (equal (F R) Q ↔
                                                                                  equal (F T) Q) ∧
                                                                                ∀ (A B : X → X → Prop),
                                                                                  edge R T A →
                                                                                    edge S U B →
                                                                                      equal (F R) (F S) →
                                                                                        equal (F A) (F B)) ∧
                                                            (∀ (F : (X → X → Prop) → X → X → Prop),
                                                                respects F →
                                                                  equal
                                                                      (F
                                                                        (State.Links
                                                                          K))
                                                                      Q ∧
                                                                    equal
                                                                        (F
                                                                          (State.Links
                                                                            L))
                                                                        Q ∧
                                                                      ∀ (t n d : X),
                                                                        Profile.IntrinsicSum
                                                                            Q e e t →
                                                                          Joint.rpow_at
                                                                              Q e o t n d →
                                                                            ∀ (R T : X → X → Prop),
                                                                              equal R
                                                                                    (State.Links
                                                                                      K) ∨
                                                                                  equal R
                                                                                    (State.Links
                                                                                      L) →
                                                                                level d R T →
                                                                                  equal (F T) Q ∧
                                                                                    (∀ (A : X → X → Prop),
                                                                                        edge R T A →
                                                                                          equal (F A) Q) ∧
                                                                                      ∀ (B : X → X → Prop),
                                                                                        edge T R B →
                                                                                          equal (F B) Q) ∧
                                                              (∀ (F : (X → X → Prop) → X → X → Prop),
                                                                  respects F →
                                                                    ∀ (R S A B : X → X → Prop),
                                                                      SameViews
                                                                          Q R →
                                                                        edge R S A →
                                                                          edge S R B →
                                                                            (equal (F A) Q ↔
                                                                                equal (F R) (F S)) ∧
                                                                              (equal (F A) (F B) ↔
                                                                                equal (F R) (F S))) ∧
                                                                ∃ t R A B,
                                                                  Profile.IntrinsicSum
                                                                      Q e e t ∧
                                                                    move R e t ∧
                                                                      pos R ∧
                                                                        edge Q R A ∧
                                                                          edge R Q B ∧
                                                                            equal (magnitude R) R ∧
                                                                              ¬equal R Q ∧
                                                                                ¬equal (magnitude A)
                                                                                    (magnitude B)) ∧
                                      (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                        have stage := fun d x T =>
                                          SameViews
                                              Q T ∧
                                            ∃ a,
                                              move T e a ∧
                                                Joint.rpow_at
                                                  Q e o a d x;
                                        have level := fun d R T =>
                                          SameViews
                                              Q R ∧
                                            ∃ x, move R e x ∧ stage d x T;
                                        have root := fun A B =>
                                          SameViews
                                              Q B ∧
                                            equal
                                              (ReadThrough
                                                Q B B)
                                              A;
                                        have edge := fun R S A =>
                                          SameViews
                                              Q A ∧
                                            equal
                                              (ReadThrough
                                                Q R A)
                                              S;
                                        have compare := fun d R U V B =>
                                          SameViews
                                              Q B ∧
                                            level d
                                              (ReadThrough
                                                Q R B)
                                              (ReadThrough
                                                Q U V);
                                        have bit := fun B b =>
                                          B e e ∧ LocalBook.SameRow Q b e ∨
                                            ¬B e e ∧ LocalBook.SameRow Q b o;
                                        have finds := fun d R P => ∃ U, level d R U ∧ P U;
                                        have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
                                        have weight := fun d R i j b =>
                                          occurs d R i j ∧
                                              LocalBook.SameRow Q b e ∨
                                            ¬occurs d R i j ∧
                                              LocalBook.SameRow Q b o;
                                        have fold := fun d R i j c =>
                                          ∀ (H : X → (X → X → Prop) → X → Prop),
                                            (∀ (k : X) (A : X → X → Prop) (b : X),
                                                LocalBook.SameRow Q k e →
                                                  SameViews
                                                      Q A →
                                                    A i j ∧
                                                          LocalBook.SameRow Q b
                                                            e ∨
                                                        ¬A i j ∧
                                                          LocalBook.SameRow Q b
                                                            o →
                                                      H k A b) →
                                              (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                                                  Profile.IntrinsicSum
                                                      Q k k l →
                                                    SameViews
                                                        Q A →
                                                      root A S →
                                                        root A T →
                                                          ¬equal S T →
                                                            H k S a →
                                                              H k T b →
                                                                Profile.IntrinsicSum
                                                                    Q a b z →
                                                                  H l A z) →
                                                H d R c;
                                        have table := fun p i j =>
                                          Joint.ap_value
                                            Q e o i j p;
                                        (∀ (t : X),
                                            Profile.IntrinsicSum Q e
                                                e t →
                                              ¬LocalBook.SameRow Q e o ∧
                                                ∀ (b : X),
                                                  Joint.rc_count
                                                        Q e o b ∧
                                                      Joint.ro_less
                                                        Q e o b t ↔
                                                    LocalBook.SameRow Q b o ∨
                                                      LocalBook.SameRow Q b
                                                        e) ∧
                                          ((∀ (R : X → X → Prop),
                                                SameViews
                                                    Q R →
                                                  ∀ (T : X → X → Prop), level e R T ↔ equal R T) ∧
                                              ∀ (d : X) (R S T U : X → X → Prop),
                                                level d R T → level d S U → equal T U → equal R S) ∧
                                            (∀ (d m : X),
                                                Joint.rc_count
                                                    Q e o d →
                                                  Profile.IntrinsicSum
                                                      Q d d m →
                                                    ∀ (R : X → X → Prop),
                                                      SameViews
                                                          Q R →
                                                        ∀ (T : X → X → Prop),
                                                          level m R T ↔ ∃ S, root R S ∧ level d S T) ∧
                                              (∀ (d : X) (R S T U V : X → X → Prop),
                                                  SameViews
                                                      Q R →
                                                    root R S →
                                                      root R T →
                                                        level d S U →
                                                          level d T V →
                                                            ∀ (B : X → X → Prop),
                                                              compare d R U V B ↔ edge S T B) ∧
                                                (∀ (R S T : X → X → Prop),
                                                    SameViews
                                                        Q R →
                                                      root R S →
                                                        root R T →
                                                          (equal S T ∨ ¬equal S T) ∧
                                                            ∀ (B : X → X → Prop),
                                                              edge S T B →
                                                                (B e e ↔ equal S T) ∧
                                                                  (equal B
                                                                        (State.Links
                                                                          L) ↔
                                                                      equal S T) ∧
                                                                    (equal B
                                                                        (State.Links
                                                                          K) ↔
                                                                      ¬equal S T)) ∧
                                                  (∀ (R : X → X → Prop),
                                                      SameViews
                                                          Q R →
                                                        ∀ (P : (X → X → Prop) → Prop),
                                                          (∀ (A B : X → X → Prop), equal A B → (P A ↔ P B)) →
                                                            (finds e R P ↔ P R)) ∧
                                                    (∀ (R : X → X → Prop),
                                                        SameViews
                                                            Q R →
                                                          ∃ S T,
                                                            root R S ∧
                                                              root R T ∧
                                                                ¬equal S T ∧
                                                                  (∀ (A : X → X → Prop),
                                                                      root R A → equal S A ∨ equal T A) ∧
                                                                    ∀ (t n d m : X),
                                                                      Profile.IntrinsicSum
                                                                          Q e e t →
                                                                        Joint.rpow_at
                                                                            Q e o t n d →
                                                                          Profile.IntrinsicSum
                                                                              Q d d m →
                                                                            (∃ U, level d S U) ∧
                                                                              (∃ V, level d T V) ∧
                                                                                (∀ (U : X → X → Prop),
                                                                                    level m R U ↔
                                                                                      level d S U ∨
                                                                                        level d T U) ∧
                                                                                  (∀ (U V : X → X → Prop),
                                                                                      level d S U →
                                                                                        level d T V →
                                                                                          ¬equal U V) ∧
                                                                                    ∀
                                                                                      (P :
                                                                                        (X → X → Prop) →
                                                                                          Prop),
                                                                                      finds m R P ↔
                                                                                        finds d S P ∨
                                                                                          finds d T P) ∧
                                                      (∀ (t : X),
                                                          Profile.IntrinsicSum
                                                              Q e e t →
                                                            ∀ (d : X) (R S T U V : X → X → Prop),
                                                              SameViews
                                                                  Q R →
                                                                root R S →
                                                                  root R T →
                                                                    level d S U →
                                                                      level d T V →
                                                                        ∃ B b,
                                                                          compare d R U V B ∧
                                                                            bit B b ∧
                                                                              Joint.rc_count
                                                                                  Q e o b ∧
                                                                                Joint.ro_less
                                                                                    Q e o b t ∧
                                                                                  (∀ (C : X → X → Prop),
                                                                                      compare d R U V C ↔
                                                                                        equal B C) ∧
                                                                                    (∀ (c : X),
                                                                                        bit B c ↔
                                                                                          LocalBook.SameRow
                                                                                            Q b c) ∧
                                                                                      (B e e ↔ equal S T) ∧
                                                                                        (LocalBook.SameRow
                                                                                              Q b e ↔
                                                                                            equal S T) ∧
                                                                                          (LocalBook.SameRow
                                                                                                Q b o ↔
                                                                                              ¬equal S T) ∧
                                                                                            (equal B
                                                                                                  (State.Links
                                                                                                    L) ↔
                                                                                                equal S T) ∧
                                                                                              (equal B
                                                                                                  (State.Links
                                                                                                    K) ↔
                                                                                                ¬equal S T)) ∧
                                                        (∀ (d m : X),
                                                            Joint.rc_count
                                                                Q e o d →
                                                              Profile.IntrinsicSum
                                                                  Q d d m →
                                                                ∀ (R U V W A B : X → X → Prop),
                                                                  level m R U →
                                                                    level m R V →
                                                                      level m R W →
                                                                        compare d R U V A →
                                                                          compare d R V W B →
                                                                            compare d R U W
                                                                              (ReadThrough
                                                                                Q A B)) ∧
                                                          (∀ (i j : X),
                                                              ∃ p,
                                                                Joint.ap_value
                                                                    Q e o i j p ∧
                                                                  ((LocalBook.SameRow
                                                                        Q p o ∧
                                                                      ∀ (T : X → X → Prop),
                                                                        SameViews
                                                                            Q T →
                                                                          ¬T i j) ∨
                                                                    ¬LocalBook.SameRow
                                                                          Q p o ∧
                                                                      ∃ a T,
                                                                        Joint.am_mul
                                                                            Q e o a p e ∧
                                                                          SameViews
                                                                              Q T ∧
                                                                            T i j ∧
                                                                              move T e a ∧
                                                                                (∀ (U : X → X → Prop),
                                                                                    SameViews
                                                                                        Q U →
                                                                                      (U i j ↔ equal T U)) ∧
                                                                                  ∀ (d : X)
                                                                                    (R : X → X → Prop),
                                                                                    SameViews
                                                                                        Q R →
                                                                                      ∀ (x : X),
                                                                                        move R e x →
                                                                                          ((∃ U,
                                                                                              level d R U ∧
                                                                                                U i j) ↔
                                                                                            Joint.rpow_at
                                                                                              Q e o a d x))) ∧
                                                            (∀ (d : X),
                                                                Joint.rc_count
                                                                    Q e o d →
                                                                  ∀ (R : X → X → Prop),
                                                                    SameViews
                                                                        Q R →
                                                                      ∀ (i j : X),
                                                                        occurs d R i j ∨ ¬occurs d R i j) ∧
                                                              (∀ (t : X),
                                                                  Profile.IntrinsicSum
                                                                      Q e e t →
                                                                    ∀ (d : X),
                                                                      Joint.rc_count
                                                                          Q e o d →
                                                                        ∀ (R : X → X → Prop),
                                                                          SameViews
                                                                              Q R →
                                                                            ∀ (i j : X),
                                                                              ∃ b,
                                                                                weight d R i j b ∧
                                                                                  Joint.rc_count
                                                                                      Q e o b ∧
                                                                                    Joint.ro_less
                                                                                        Q e o b t ∧
                                                                                      ∀ (c : X),
                                                                                        weight d R i j c ↔
                                                                                          LocalBook.SameRow
                                                                                            Q b c) ∧
                                                                (∀ (d : X),
                                                                    LocalBook.SameRow
                                                                        Q d e →
                                                                      ∀ (R : X → X → Prop),
                                                                        SameViews
                                                                            Q R →
                                                                          ∀ (i j : X),
                                                                            occurs d R i j ↔ R i j) ∧
                                                                  (∀ (R S T : X → X → Prop),
                                                                      SameViews
                                                                          Q R →
                                                                        root R S →
                                                                          root R T →
                                                                            ¬equal S T →
                                                                              ∀ (d m : X),
                                                                                Joint.rc_count
                                                                                    Q e o d →
                                                                                  Profile.IntrinsicSum
                                                                                      Q d d m →
                                                                                    ∀ (i j : X),
                                                                                      (occurs m R i j ↔
                                                                                          occurs d S i j ∨
                                                                                            occurs d T i j) ∧
                                                                                        ¬(occurs d S i j ∧
                                                                                              occurs d T i
                                                                                                j) ∧
                                                                                          ∀ (a b : X),
                                                                                            weight d S i j a →
                                                                                              weight d T i j
                                                                                                  b →
                                                                                                ∀ (c : X),
                                                                                                  weight m R i
                                                                                                      j c ↔
                                                                                                    Profile.IntrinsicSum
                                                                                                      Q a b
                                                                                                      c) ∧
                                                                    (∀ (d : X) (R : X → X → Prop) (i j c : X),
                                                                        fold d R i j c →
                                                                          Joint.rc_count
                                                                              Q e o d ∧
                                                                            weight d R i j c) ∧
                                                                      (∀ (t n d : X),
                                                                          Profile.IntrinsicSum
                                                                              Q e e t →
                                                                            Joint.rpow_at
                                                                                Q e o t n d →
                                                                              ∀ (R : X → X → Prop),
                                                                                SameViews
                                                                                    Q R →
                                                                                  ∀ (i j : X),
                                                                                    (∀ (c : X),
                                                                                        fold d R i j c ↔
                                                                                          weight d R i j c) ∧
                                                                                      ∃ b,
                                                                                        fold d R i j b ∧
                                                                                          Joint.rc_count
                                                                                              Q e o b ∧
                                                                                            Joint.ro_less
                                                                                                Q e o b t ∧
                                                                                              ∀ (c : X),
                                                                                                fold d R i j
                                                                                                    c ↔
                                                                                                  LocalBook.SameRow
                                                                                                    Q b c) ∧
                                                                        (∀ (R : X → X → Prop),
                                                                            SameViews
                                                                                Q R →
                                                                              ∃ S T,
                                                                                root R S ∧
                                                                                  root R T ∧
                                                                                    ¬equal S T ∧
                                                                                      ∀ (t n d m : X),
                                                                                        Profile.IntrinsicSum
                                                                                            Q e e t →
                                                                                          Joint.rpow_at
                                                                                              Q e o t n d →
                                                                                            Profile.IntrinsicSum
                                                                                                Q d d m →
                                                                                              ∃ j k,
                                                                                                fold m R e j
                                                                                                    e ∧
                                                                                                  fold d S e j
                                                                                                      e ∧
                                                                                                    fold d T e
                                                                                                        j o ∧
                                                                                                      fold m R
                                                                                                          e k
                                                                                                          e ∧
                                                                                                        fold d
                                                                                                            S
                                                                                                            e
                                                                                                            k
                                                                                                            o ∧
                                                                                                          fold
                                                                                                              d
                                                                                                              T
                                                                                                              e
                                                                                                              k
                                                                                                              e ∧
                                                                                                            ¬LocalBook.SameRow
                                                                                                                Q
                                                                                                                j
                                                                                                                k) ∧
                                                                          ∀ (t n d : X),
                                                                            Profile.IntrinsicSum
                                                                                Q e e t →
                                                                              Joint.rpow_at
                                                                                  Q e o t n d →
                                                                                ∀ (R : X → X → Prop),
                                                                                  SameViews
                                                                                      Q R →
                                                                                    (∀ (i j p : X),
                                                                                        Joint.ap_value
                                                                                            Q e o i j p →
                                                                                          (fold d R i j e ↔
                                                                                            level d R
                                                                                              (table p))) ∧
                                                                                      (∀ (U : X → X → Prop),
                                                                                          level d R U ↔
                                                                                            ∃ j p,
                                                                                              Joint.ap_value
                                                                                                  Q e o e j
                                                                                                  p ∧
                                                                                                fold d R e j
                                                                                                    e ∧
                                                                                                  equal U
                                                                                                    (table
                                                                                                      p)) ∧
                                                                                        ∀
                                                                                          (P :
                                                                                            (X → X → Prop) →
                                                                                              Prop),
                                                                                          (∀
                                                                                              (U V :
                                                                                                X → X → Prop),
                                                                                              equal U V →
                                                                                                (P U ↔ P V)) →
                                                                                            (finds d R P ↔
                                                                                              ∃ j p,
                                                                                                Joint.ap_value
                                                                                                    Q e o e j
                                                                                                    p ∧
                                                                                                  fold d R e j
                                                                                                      e ∧
                                                                                                    P
                                                                                                      (table
                                                                                                        p))) ∧
                                        (have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                                          have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                                          have stage := fun d x T =>
                                            SameViews
                                                Q T ∧
                                              ∃ a,
                                                move T e a ∧
                                                  Joint.rpow_at
                                                    Q e o a d x;
                                          have level := fun d R T =>
                                            SameViews
                                                Q R ∧
                                              ∃ x, move R e x ∧ stage d x T;
                                          have root := fun A B =>
                                            SameViews
                                                Q B ∧
                                              equal
                                                (ReadThrough
                                                  Q B B)
                                                A;
                                          have edge := fun R S A =>
                                            SameViews
                                                Q A ∧
                                              equal
                                                (ReadThrough
                                                  Q R A)
                                                S;
                                          have stable := fun F =>
                                            ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                                          have binary := fun d R F =>
                                            stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
                                          have same := fun d F U V =>
                                            ∀ (A : X → X → Prop),
                                              level d Q A →
                                                (F
                                                    (ReadThrough
                                                      Q A U) ↔
                                                  F
                                                    (ReadThrough
                                                      Q A V));
                                          have holds := fun d R F A =>
                                            ∀ (U : X → X → Prop),
                                              level d R U →
                                                (F U ↔
                                                  F
                                                    (ReadThrough
                                                      Q U A));
                                          have lower := fun F R => ∃ U, root R U ∧ F U;
                                          have finds := fun d R P => ∃ U, level d R U ∧ P U;
                                          have cut := fun t n d R F j k q h G =>
                                            Profile.IntrinsicSum Q j
                                                k n ∧
                                              Joint.rpow_at
                                                  Q e o t j q ∧
                                                Joint.rpow_at
                                                    Q e o t k h ∧
                                                  binary q R G ∧
                                                    (∀ (U : X → X → Prop),
                                                        level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                                                      (∀ (A : X → X → Prop),
                                                          level q R A →
                                                            ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                                                        (∀ (A B : X → X → Prop),
                                                            level q R A →
                                                              level q R B → (same q G A B ↔ equal A B)) ∧
                                                          ∀ (A B U V : X → X → Prop),
                                                            level q R A →
                                                              level q R B →
                                                                level h A U →
                                                                  level h B V → (same d F U V ↔ equal A B);
                                          have opposite := fun x y =>
                                            ∃ a b c g,
                                              Joint.ap_value
                                                  Q e o x e a ∧
                                                Joint.ap_value
                                                    Q e o x f b ∧
                                                  Joint.ap_value
                                                      Q e o y e c ∧
                                                    Joint.ap_value
                                                        Q e o y f g ∧
                                                      Profile.IntrinsicSum
                                                          Q a c o ∧
                                                        Profile.IntrinsicSum
                                                          Q b g o;
                                          have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
                                          have paired := fun U =>
                                            ReadThrough
                                              Q U (cross U);
                                          have factors := fun d R F =>
                                            ∃ G,
                                              stable G ∧
                                                ∀ (U : X → X → Prop), level d R U → (F U ↔ G (paired U));
                                          have ask := fun S j U =>
                                            ReadThrough
                                              Q U
                                              (ReadThrough
                                                Q S U)
                                              e j;
                                          (∀ (d : X),
                                              Joint.rc_count
                                                  Q e o d →
                                                level d Q Q) ∧
                                            (∀ (d m : X),
                                                Joint.rc_count
                                                    Q e o d →
                                                  Profile.IntrinsicSum
                                                      Q d d m →
                                                    ∀ (R U : X → X → Prop),
                                                      level m R U ↔
                                                        SameViews
                                                            Q U ∧
                                                          level d R
                                                            (ReadThrough
                                                              Q U U)) ∧
                                              (∀ (d : X) (R U V A : X → X → Prop),
                                                  level d R U → edge U V A → (level d R V ↔ level d Q A)) ∧
                                                (∀ (d : X) (R U V : X → X → Prop),
                                                    level d R U →
                                                      level d R V →
                                                        ∃ A,
                                                          level d Q A ∧
                                                            edge U V A ∧
                                                              ∀ (B : X → X → Prop), edge U V B ↔ equal A B) ∧
                                                  (∀ (t n d : X),
                                                      Profile.IntrinsicSum
                                                          Q e e t →
                                                        Joint.rpow_at
                                                            Q e o t n d →
                                                          ∀ (A : X → X → Prop),
                                                            level d Q A →
                                                              ¬equal A Q →
                                                                ∀ (H : (X → X → Prop) → Prop),
                                                                  stable H →
                                                                    H A →
                                                                      (∀ (B : X → X → Prop),
                                                                          SameViews
                                                                              Q B →
                                                                            H B →
                                                                              H
                                                                                (ReadThrough
                                                                                  Q B B)) →
                                                                        H
                                                                          (State.Links
                                                                            K)) ∧
                                                    (∀ (d : X) (R U V A : X → X → Prop),
                                                        level d R U →
                                                          level d R V →
                                                            edge U V A →
                                                              ∀ (F : (X → X → Prop) → Prop),
                                                                stable F → (same d F U V ↔ holds d R F A)) ∧
                                                      (∀ (t n d : X),
                                                          Profile.IntrinsicSum
                                                              Q e e t →
                                                            Joint.rpow_at
                                                                Q e o t n d →
                                                              ∀ (R : X → X → Prop)
                                                                (F : (X → X → Prop) → Prop),
                                                                stable F →
                                                                  ∀ (U V : X → X → Prop),
                                                                    level d R U →
                                                                      level d R V →
                                                                        same d F U V →
                                                                          ¬equal U V →
                                                                            holds d R F
                                                                              (State.Links
                                                                                K)) ∧
                                                        (∀ (t n d : X),
                                                            Profile.IntrinsicSum
                                                                Q e e t →
                                                              Joint.rpow_at
                                                                  Q e o t n d →
                                                                ∀ (R : X → X → Prop),
                                                                  SameViews
                                                                      Q R →
                                                                    ∀ (F : (X → X → Prop) → Prop),
                                                                      binary d R F →
                                                                        finds d R F ∨
                                                                          ∀ (U : X → X → Prop),
                                                                            level d R U → ¬F U) ∧
                                                          (∀ (U : X → X → Prop),
                                                              SameViews
                                                                  Q U →
                                                                root
                                                                    (ReadThrough
                                                                      Q U U)
                                                                    (ReadThrough
                                                                      Q U
                                                                      (State.Links
                                                                        K)) ∧
                                                                  ¬equal U
                                                                      (ReadThrough
                                                                        Q U
                                                                        (State.Links
                                                                          K))) ∧
                                                            (∀ (d m : X),
                                                                Joint.rc_count
                                                                    Q e o d →
                                                                  Profile.IntrinsicSum
                                                                      Q d d m →
                                                                    ∀ (R : X → X → Prop)
                                                                      (F : (X → X → Prop) → Prop),
                                                                      stable F →
                                                                        (holds m R F
                                                                            (State.Links
                                                                              K) ↔
                                                                          ∀ (U : X → X → Prop),
                                                                            level m R U →
                                                                              (F U ↔
                                                                                lower F
                                                                                  (ReadThrough
                                                                                    Q U U)))) ∧
                                                              (∀ (t n d : X),
                                                                  Profile.IntrinsicSum
                                                                      Q e e t →
                                                                    Joint.rpow_at
                                                                        Q e o t n d →
                                                                      ∀ (R : X → X → Prop),
                                                                        SameViews
                                                                            Q R →
                                                                          ∀ (F G : (X → X → Prop) → Prop),
                                                                            binary d R F →
                                                                              binary d R G →
                                                                                (∀ (U : X → X → Prop),
                                                                                    level d R U →
                                                                                      (F U ↔ G U)) ∨
                                                                                  ∃ U,
                                                                                    level d R U ∧
                                                                                      ¬(F U ↔ G U)) ∧
                                                                (∀ (t n d : X),
                                                                    Profile.IntrinsicSum
                                                                        Q e e t →
                                                                      Joint.rpow_at
                                                                          Q e o t n d →
                                                                        ∀ (R : X → X → Prop)
                                                                          (F : (X → X → Prop) → Prop),
                                                                          binary d R F →
                                                                            ∀ (U V : X → X → Prop),
                                                                              level d R U →
                                                                                level d R V →
                                                                                  same d F U V ∨
                                                                                    ∃ A,
                                                                                      level d Q A ∧
                                                                                        ¬(F
                                                                                              (ReadThrough
                                                                                                Q A U) ↔
                                                                                            F
                                                                                              (ReadThrough
                                                                                                Q A V))) ∧
                                                                  (∀ (t n d m : X),
                                                                      Profile.IntrinsicSum
                                                                          Q e e t →
                                                                        Joint.rpow_at
                                                                            Q e o t n d →
                                                                          Profile.IntrinsicSum
                                                                              Q d d m →
                                                                            ∀ (R : X → X → Prop),
                                                                              SameViews
                                                                                  Q R →
                                                                                ∀ (F : (X → X → Prop) → Prop),
                                                                                  binary m R F →
                                                                                    holds m R F
                                                                                        (State.Links
                                                                                          K) ∨
                                                                                      ∃ U,
                                                                                        level m R U ∧
                                                                                          ¬(F U ↔
                                                                                              F
                                                                                                (ReadThrough
                                                                                                  Q U
                                                                                                  (State.Links
                                                                                                    K)))) ∧
                                                                    (∀ (d m : X),
                                                                        Joint.rc_count
                                                                            Q e o d →
                                                                          Profile.IntrinsicSum
                                                                              Q d d m →
                                                                            ∀ (R : X → X → Prop)
                                                                              (F : (X → X → Prop) → Prop),
                                                                              binary m R F →
                                                                                holds m R F
                                                                                    (State.Links
                                                                                      K) →
                                                                                  binary d R (lower F) ∧
                                                                                    (∀ (V : X → X → Prop),
                                                                                        level d R V →
                                                                                          ∀
                                                                                            (U :
                                                                                              X → X → Prop),
                                                                                            root V U →
                                                                                              (F U ↔
                                                                                                lower F V)) ∧
                                                                                      ∀ (U V : X → X → Prop),
                                                                                        level m R U →
                                                                                          level m R V →
                                                                                            (same m F U V ↔
                                                                                              same d (lower F)
                                                                                                (ReadThrough
                                                                                                  Q U U)
                                                                                                (ReadThrough
                                                                                                  Q V V))) ∧
                                                                      (∀ (t n d : X),
                                                                          Profile.IntrinsicSum
                                                                              Q e e t →
                                                                            Joint.rpow_at
                                                                                Q e o t n d →
                                                                              ∀ (R : X → X → Prop)
                                                                                (F : (X → X → Prop) → Prop),
                                                                                stable F →
                                                                                  ¬holds d R F
                                                                                        (State.Links
                                                                                          K) →
                                                                                    ∀ (U V : X → X → Prop),
                                                                                      level d R U →
                                                                                        level d R V →
                                                                                          (same d F U V ↔
                                                                                            equal U V)) ∧
                                                                        (∀ (t n d : X),
                                                                            Profile.IntrinsicSum
                                                                                Q e e t →
                                                                              Joint.rpow_at
                                                                                  Q e o t n d →
                                                                                ∀ (R : X → X → Prop),
                                                                                  SameViews
                                                                                      Q R →
                                                                                    ∀
                                                                                      (F :
                                                                                        (X → X → Prop) →
                                                                                          Prop),
                                                                                      binary d R F →
                                                                                        ∃ j k q h G,
                                                                                          cut t n d R F j k q
                                                                                            h G) ∧
                                                                          (∀ (t n d : X),
                                                                              Profile.IntrinsicSum
                                                                                  Q e e t →
                                                                                Joint.rpow_at
                                                                                    Q e o t n d →
                                                                                  ∀ (R : X → X → Prop),
                                                                                    SameViews
                                                                                        Q R →
                                                                                      ∀
                                                                                        (F :
                                                                                          (X → X → Prop) →
                                                                                            Prop)
                                                                                        (j k q h : X)
                                                                                        (G :
                                                                                          (X → X → Prop) →
                                                                                            Prop),
                                                                                        cut t n d R F j k q h
                                                                                            G →
                                                                                          (finds d R F ↔
                                                                                              finds q R G) ∧
                                                                                            (∀
                                                                                                (A :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                level q R A →
                                                                                                  (∃ U,
                                                                                                      level h
                                                                                                        A U) ∧
                                                                                                    (G A ↔
                                                                                                      ∀
                                                                                                        (U :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop),
                                                                                                        level
                                                                                                            h
                                                                                                            A
                                                                                                            U →
                                                                                                          level
                                                                                                              d
                                                                                                              R
                                                                                                              U ∧
                                                                                                            F
                                                                                                              U)) ∧
                                                                                              ∃ I,
                                                                                                (∀ (i : X),
                                                                                                    Joint.rc_count
                                                                                                        Q e o
                                                                                                        i →
                                                                                                      Joint.ro_less
                                                                                                          Q e
                                                                                                          o i
                                                                                                          q →
                                                                                                        ∃ U,
                                                                                                          I i
                                                                                                            U) ∧
                                                                                                  (∀
                                                                                                      (U :
                                                                                                        X →
                                                                                                          X →
                                                                                                            Prop),
                                                                                                      level d
                                                                                                          R
                                                                                                          U ↔
                                                                                                        ∃ i,
                                                                                                          I i
                                                                                                            U) ∧
                                                                                                    ∀ (i : X)
                                                                                                      (U :
                                                                                                        X →
                                                                                                          X →
                                                                                                            Prop),
                                                                                                      I i U →
                                                                                                        Joint.rc_count
                                                                                                            Q
                                                                                                            e
                                                                                                            o
                                                                                                            i ∧
                                                                                                          Joint.ro_less
                                                                                                              Q
                                                                                                              e
                                                                                                              o
                                                                                                              i
                                                                                                              q ∧
                                                                                                            ∀
                                                                                                              (l :
                                                                                                                X)
                                                                                                              (V :
                                                                                                                X →
                                                                                                                  X →
                                                                                                                    Prop),
                                                                                                              I
                                                                                                                  l
                                                                                                                  V →
                                                                                                                (LocalBook.SameRow
                                                                                                                    Q
                                                                                                                    i
                                                                                                                    l ↔
                                                                                                                  same
                                                                                                                    d
                                                                                                                    F
                                                                                                                    U
                                                                                                                    V)) ∧
                                                                            ((∀ (x : X),
                                                                                  ∃ y,
                                                                                    opposite x y ∧
                                                                                      ∀ (z : X),
                                                                                        opposite x z ↔
                                                                                          LocalBook.SameRow
                                                                                            Q y z) ∧
                                                                                ∀ (x y : X),
                                                                                  (opposite x y ↔
                                                                                      Profile.IntrinsicSum
                                                                                        Q x y o) ∧
                                                                                    (opposite x y ↔
                                                                                      ∀ (i : X),
                                                                                        State.Links
                                                                                            K x i ↔
                                                                                          State.Links
                                                                                            L y i)) ∧
                                                                              (∀ (x n : X),
                                                                                  opposite x n →
                                                                                    ∀ (y : X),
                                                                                      ∃ c b,
                                                                                        K x y c ∧
                                                                                          L n y b ∧
                                                                                            (∀ (a : X),
                                                                                                K x y a →
                                                                                                  LocalBook.SameRow
                                                                                                    Q a c) ∧
                                                                                              (∀ (a : X),
                                                                                                  L n y a →
                                                                                                    LocalBook.SameRow
                                                                                                      Q a b) ∧
                                                                                                Joint.ac_recip
                                                                                                    Q e o c
                                                                                                    b ∧
                                                                                                  Joint.ac_recip
                                                                                                      Q e o b
                                                                                                      c ∧
                                                                                                    (LocalBook.SameRow
                                                                                                          Q c
                                                                                                          o ↔
                                                                                                        State.Links
                                                                                                          K x
                                                                                                          y) ∧
                                                                                                      (LocalBook.SameRow
                                                                                                            Q
                                                                                                            b
                                                                                                            o ↔
                                                                                                          State.Links
                                                                                                            L
                                                                                                            n
                                                                                                            y) ∧
                                                                                                        ((∀
                                                                                                            (p
                                                                                                              z :
                                                                                                              X),
                                                                                                            Joint.am_mul
                                                                                                                Q
                                                                                                                e
                                                                                                                o
                                                                                                                c
                                                                                                                p
                                                                                                                z ↔
                                                                                                              Joint.am_mul
                                                                                                                Q
                                                                                                                e
                                                                                                                o
                                                                                                                b
                                                                                                                z
                                                                                                                p) ↔
                                                                                                          ¬State.Links
                                                                                                              K
                                                                                                              x
                                                                                                              y)) ∧
                                                                                (∀ (U : X → X → Prop),
                                                                                    SameViews
                                                                                        Q U →
                                                                                      SameViews
                                                                                          Q (cross U) ∧
                                                                                        equal (cross U)
                                                                                            (ReadThrough
                                                                                              Q U
                                                                                              (State.Links
                                                                                                K)) ∧
                                                                                          equal
                                                                                              (cross
                                                                                                (cross U))
                                                                                              U ∧
                                                                                            ¬equal U
                                                                                                  (cross U) ∧
                                                                                              root
                                                                                                (ReadThrough
                                                                                                  Q U U)
                                                                                                (cross U)) ∧
                                                                                  (∀ (U : X → X → Prop),
                                                                                      SameViews
                                                                                          Q U →
                                                                                        SameViews
                                                                                            Q (paired U) ∧
                                                                                          equal (paired U)
                                                                                              (cross
                                                                                                (ReadThrough
                                                                                                  Q U U)) ∧
                                                                                            equal
                                                                                                (cross
                                                                                                  (paired U))
                                                                                                (ReadThrough
                                                                                                  Q U U) ∧
                                                                                              ∀
                                                                                                (V :
                                                                                                  X →
                                                                                                    X → Prop),
                                                                                                SameViews
                                                                                                    Q V →
                                                                                                  (equal
                                                                                                        (cross
                                                                                                          U)
                                                                                                        (cross
                                                                                                          V) ↔
                                                                                                      equal U
                                                                                                        V) ∧
                                                                                                    (equal
                                                                                                          (paired
                                                                                                            U)
                                                                                                          (paired
                                                                                                            V) ↔
                                                                                                        equal
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            U)
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            V
                                                                                                            V)) ∧
                                                                                                      (equal
                                                                                                          (paired
                                                                                                            U)
                                                                                                          (paired
                                                                                                            V) ↔
                                                                                                        equal
                                                                                                            U
                                                                                                            V ∨
                                                                                                          equal
                                                                                                            (cross
                                                                                                              U)
                                                                                                            V)) ∧
                                                                                    (∀ (d m : X),
                                                                                        Joint.rc_count
                                                                                            Q e o d →
                                                                                          Profile.IntrinsicSum
                                                                                              Q d d m →
                                                                                            ∀
                                                                                              (R :
                                                                                                X → X → Prop)
                                                                                              (F :
                                                                                                (X →
                                                                                                    X →
                                                                                                      Prop) →
                                                                                                  Prop),
                                                                                              stable F →
                                                                                                (factors m R
                                                                                                      F ↔
                                                                                                    ∀
                                                                                                      (U :
                                                                                                        X →
                                                                                                          X →
                                                                                                            Prop),
                                                                                                      level m
                                                                                                          R
                                                                                                          U →
                                                                                                        (F U ↔
                                                                                                          F
                                                                                                            (cross
                                                                                                              U))) ∧
                                                                                                  (factors m R
                                                                                                        F ↔
                                                                                                      holds m
                                                                                                        R F
                                                                                                        (State.Links
                                                                                                          K)) ∧
                                                                                                    (factors m
                                                                                                        R F ↔
                                                                                                      ∀
                                                                                                        (A :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop),
                                                                                                        level
                                                                                                            d
                                                                                                            R
                                                                                                            A →
                                                                                                          ∀
                                                                                                            (U :
                                                                                                              X →
                                                                                                                X →
                                                                                                                  Prop),
                                                                                                            root
                                                                                                                A
                                                                                                                U →
                                                                                                              (F
                                                                                                                  U ↔
                                                                                                                lower
                                                                                                                  F
                                                                                                                  A))) ∧
                                                                                      (∀ (A S : X → X → Prop),
                                                                                          SameViews
                                                                                              Q A →
                                                                                            SameViews
                                                                                                Q S →
                                                                                              equal
                                                                                                  (ReadThrough
                                                                                                    Q
                                                                                                    (cross S)
                                                                                                    (cross A))
                                                                                                  (ReadThrough
                                                                                                    Q S A) ∧
                                                                                                ∀
                                                                                                  (U :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  root A U →
                                                                                                    equal
                                                                                                        (paired
                                                                                                          U)
                                                                                                        (cross
                                                                                                          A) ∧
                                                                                                      equal
                                                                                                        (ReadThrough
                                                                                                          Q U
                                                                                                          (ReadThrough
                                                                                                            Q
                                                                                                            S
                                                                                                            U))
                                                                                                        (ReadThrough
                                                                                                          Q
                                                                                                          (cross
                                                                                                            S)
                                                                                                          (cross
                                                                                                            A))) ∧
                                                                                        (∀ (d m : X),
                                                                                            Joint.rc_count
                                                                                                Q e o d →
                                                                                              Profile.IntrinsicSum
                                                                                                  Q d d m →
                                                                                                ∀
                                                                                                  (R S :
                                                                                                    X →
                                                                                                      X →
                                                                                                        Prop),
                                                                                                  SameViews
                                                                                                      Q S →
                                                                                                    ∀
                                                                                                      (i j :
                                                                                                        X),
                                                                                                      (factors
                                                                                                          m R
                                                                                                          fun
                                                                                                            U =>
                                                                                                          ReadThrough
                                                                                                            Q
                                                                                                            U
                                                                                                            (ReadThrough
                                                                                                              Q
                                                                                                              S
                                                                                                              U)
                                                                                                            i
                                                                                                            j) ∧
                                                                                                        ((finds
                                                                                                              m
                                                                                                              R
                                                                                                              fun
                                                                                                                U =>
                                                                                                              ReadThrough
                                                                                                                Q
                                                                                                                U
                                                                                                                (ReadThrough
                                                                                                                  Q
                                                                                                                  S
                                                                                                                  U)
                                                                                                                i
                                                                                                                j) ↔
                                                                                                            finds
                                                                                                              d
                                                                                                              R
                                                                                                              fun
                                                                                                                A =>
                                                                                                              ReadThrough
                                                                                                                Q
                                                                                                                (cross
                                                                                                                  S)
                                                                                                                (cross
                                                                                                                  A)
                                                                                                                i
                                                                                                                j) ∧
                                                                                                          ∀
                                                                                                            (A :
                                                                                                              X →
                                                                                                                X →
                                                                                                                  Prop),
                                                                                                            level
                                                                                                                d
                                                                                                                R
                                                                                                                A →
                                                                                                              (∃
                                                                                                                  U,
                                                                                                                  root
                                                                                                                    A
                                                                                                                    U) ∧
                                                                                                                ∀
                                                                                                                  (U :
                                                                                                                    X →
                                                                                                                      X →
                                                                                                                        Prop),
                                                                                                                  root
                                                                                                                      A
                                                                                                                      U →
                                                                                                                    level
                                                                                                                        m
                                                                                                                        R
                                                                                                                        U ∧
                                                                                                                      (ReadThrough
                                                                                                                          Q
                                                                                                                          U
                                                                                                                          (ReadThrough
                                                                                                                            Q
                                                                                                                            S
                                                                                                                            U)
                                                                                                                          i
                                                                                                                          j ↔
                                                                                                                        ReadThrough
                                                                                                                          Q
                                                                                                                          (cross
                                                                                                                            S)
                                                                                                                          (cross
                                                                                                                            A)
                                                                                                                          i
                                                                                                                          j)) ∧
                                                                                          (∀ (d : X)
                                                                                              (R :
                                                                                                X → X → Prop)
                                                                                              (i j : X),
                                                                                              binary d R
                                                                                                fun U =>
                                                                                                U i j) ∧
                                                                                            (∀ (t n d m : X),
                                                                                                Profile.IntrinsicSum
                                                                                                    Q e e t →
                                                                                                  Joint.rpow_at
                                                                                                      Q e o t
                                                                                                      n d →
                                                                                                    Profile.IntrinsicSum
                                                                                                        Q d d
                                                                                                        m →
                                                                                                      ∀
                                                                                                        (R U :
                                                                                                          X →
                                                                                                            X →
                                                                                                              Prop),
                                                                                                        level
                                                                                                            m
                                                                                                            R
                                                                                                            U →
                                                                                                          ∃ j,
                                                                                                            U
                                                                                                                e
                                                                                                                j ∧
                                                                                                              level
                                                                                                                  m
                                                                                                                  R
                                                                                                                  (cross
                                                                                                                    U) ∧
                                                                                                                ¬cross
                                                                                                                      U
                                                                                                                      e
                                                                                                                      j ∧
                                                                                                                  (¬factors
                                                                                                                        m
                                                                                                                        R
                                                                                                                        fun
                                                                                                                          V =>
                                                                                                                        V
                                                                                                                          e
                                                                                                                          j) ∧
                                                                                                                    (∀
                                                                                                                        (V
                                                                                                                          W :
                                                                                                                          X →
                                                                                                                            X →
                                                                                                                              Prop),
                                                                                                                        level
                                                                                                                            m
                                                                                                                            R
                                                                                                                            V →
                                                                                                                          level
                                                                                                                              m
                                                                                                                              R
                                                                                                                              W →
                                                                                                                            (same
                                                                                                                                m
                                                                                                                                (fun
                                                                                                                                    A =>
                                                                                                                                  A
                                                                                                                                    e
                                                                                                                                    j)
                                                                                                                                V
                                                                                                                                W ↔
                                                                                                                              equal
                                                                                                                                V
                                                                                                                                W)) ∧
                                                                                                                      ∀
                                                                                                                        (V
                                                                                                                          W :
                                                                                                                          X →
                                                                                                                            X →
                                                                                                                              Prop),
                                                                                                                        level
                                                                                                                            m
                                                                                                                            R
                                                                                                                            V →
                                                                                                                          level
                                                                                                                              m
                                                                                                                              R
                                                                                                                              W →
                                                                                                                            ¬equal
                                                                                                                                  V
                                                                                                                                  W →
                                                                                                                              ∃
                                                                                                                                A,
                                                                                                                                level
                                                                                                                                    m
                                                                                                                                    Q
                                                                                                                                    A ∧
                                                                                                                                  ¬(ReadThrough
                                                                                                                                        Q
                                                                                                                                        A
                                                                                                                                        V
                                                                                                                                        e
                                                                                                                                        j ↔
                                                                                                                                      ReadThrough
                                                                                                                                        Q
                                                                                                                                        A
                                                                                                                                        W
                                                                                                                                        e
                                                                                                                                        j)) ∧
                                                                                              ∀
                                                                                                (t n l d m :
                                                                                                  X),
                                                                                                Profile.IntrinsicSum
                                                                                                    Q e e t →
                                                                                                  Joint.rpow_at
                                                                                                      Q e o t
                                                                                                      n d →
                                                                                                    Profile.IntrinsicSum
                                                                                                        Q n e
                                                                                                        l →
                                                                                                      Profile.IntrinsicSum
                                                                                                          Q d
                                                                                                          d
                                                                                                          m →
                                                                                                        ∀
                                                                                                          (R
                                                                                                            S :
                                                                                                            X →
                                                                                                              X →
                                                                                                                Prop),
                                                                                                          SameViews
                                                                                                              Q
                                                                                                              S →
                                                                                                            ∀
                                                                                                              (U :
                                                                                                                X →
                                                                                                                  X →
                                                                                                                    Prop),
                                                                                                              level
                                                                                                                  m
                                                                                                                  R
                                                                                                                  U →
                                                                                                                ∃
                                                                                                                  j,
                                                                                                                  ask
                                                                                                                      S
                                                                                                                      j
                                                                                                                      U ∧
                                                                                                                    binary
                                                                                                                        m
                                                                                                                        R
                                                                                                                        (ask
                                                                                                                          S
                                                                                                                          j) ∧
                                                                                                                      ∃
                                                                                                                        k
                                                                                                                        h,
                                                                                                                        cut
                                                                                                                          t
                                                                                                                          l
                                                                                                                          m
                                                                                                                          R
                                                                                                                          (ask
                                                                                                                            S
                                                                                                                            j)
                                                                                                                          n
                                                                                                                          k
                                                                                                                          d
                                                                                                                          h
                                                                                                                          (lower
                                                                                                                            (ask
                                                                                                                              S
                                                                                                                              j))) ∧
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
                                                              ¬LocalBook.SameRow
                                                                    Q s t →
                                                                (∀ (z : X),
                                                                    (∀ (i : X), R x i ↔ Q z i) ↔
                                                                      Q s z ∧ Q t z) ∧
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
                                                            (∀ (a : X), R x a ↔ Q y a) ↔
                                                              ∀ (a : X), T y a ↔ Q x a) ∧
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
                                                  Profile.IntrinsicSum
                                                      Q e n o ∧
                                                    (∃ i, Q n i) ∧ ¬∃ t, Q e t ∧ Q n t) ∧
                                                (∃ x,
                                                    Q e x ∧
                                                      ¬LocalBook.SameRow Q e
                                                            x ∧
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
                                                        ¬LocalBook.SameRow Q t
                                                            u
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
- **Shortest path**  `complexity_return` → `branch_agree` → `branch_same_scale`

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
- **Shortest path**  `complexity_return` → `branch_composition` → `branch_compact`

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

### `branch_count_row`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. **`w`** (`Joint.rw_marked`), 12. **`h`** (`Joint.rc_count`), 13. **`ab`** (`LocalBook.SameRow`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `Profile.IntrinsicSum`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_trans`, `Joint.rc_cases`, `Joint.rc_null`, `Joint.rc_succ`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Joint.rc_count`, `Joint.rw_marked`, `LocalBook.SameRow`
- **Shortest path**  `complexity_return` → `branch_binary` → `branch_count_row`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o a →
      LocalBook.SameRow Q a b →
        Joint.rc_count
          Q e o b
```

### `branch_add`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `c`, 12. **`w`** (`Joint.rw_marked`), 13. **`ha`** (`Joint.rc_count`), 14. **`hb`** (`Joint.rc_count`), 15. **`ab`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `branch_count_row`, `Joint.ag_laws.reversible`, `Joint.an_group`, `Joint.rc_add_step`, `Joint.rc_add_zero`, `Joint.rc_induct`, `Joint.rc_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_fold_sound` → `branch_add`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b c : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o a →
      Joint.rc_count
          Q e o b →
        Profile.IntrinsicSum Q a b c →
          Joint.rc_count
            Q e o c
```

### `branch_lower`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `i`, 11. `j`, 12. **`w`** (`Joint.rw_marked`), 13. **`hd`** (`Joint.rc_count`), 14. **`hj`** (`Joint.rc_count`), 15. **`dj`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `branch_add`, `Joint.am_rev`, `Joint.rc_add_zero`, `Joint.rc_cases`, `Joint.ro_reverse`, `Joint.ro_strict`, `Joint.roc_gap`, `Joint.roc_live`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `Not`
- **Shortest path**  `complexity_return` → `branch_binary` → `branch_first` → `branch_lower`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d i j : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      Joint.rc_count
          Q e o j →
        Profile.IntrinsicSum Q d j i →
          ¬Joint.ro_less
              Q e o i d
```

### `branch_shift`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `i`, 11. `j`, 12. `m`, 13. **`w`** (`Joint.rw_marked`), 14. **`hd`** (`Joint.rc_count`), 15. **`dd`** (`Profile.IntrinsicSum`), 16. **`hj`** (`Joint.rc_count`), 17. **`dj`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `branch_add`, `Joint.ag_laws.cancel`, `Joint.ag_laws.reversible`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.an_group`, `Joint.an_swap`, `Joint.az_rotate`, `Joint.roc_gap`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_binary` → `branch_cut` → `branch_shift`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d i j m : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      Profile.IntrinsicSum Q d d m →
        Joint.rc_count
            Q e o j →
          Profile.IntrinsicSum Q d j i →
            (Joint.ro_less
                Q e o j d ↔
              Joint.ro_less
                Q e o i m)
```

### `branch_cut`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `i`, 11. `m`, 12. **`w`** (`Joint.rw_marked`), 13. **`hd`** (`Joint.rc_count`), 14. **`dd`** (`Profile.IntrinsicSum`), 15. **`hi`** (`Joint.rc_count`), 16. **`lt`** (`Joint.ro_less`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_shift`, `Joint.am_refl`, `Joint.am_rev`, `Joint.rc_add_zero`, `Joint.rc_cases`, `Joint.rc_distance`, `Joint.rc_null`, `Joint.roc_gap`, `Joint.roc_live`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `Exists`, `Or`
- **Shortest path**  `complexity_return` → `branch_binary` → `branch_cut`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d i m : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      Profile.IntrinsicSum Q d d m →
        Joint.rc_count
            Q e o i →
          Joint.ro_less
              Q e o i m →
            Joint.ro_less
                Q e o i d ∨
              ∃ j,
                Joint.rc_count
                    Q e o j ∧
                  Joint.ro_less
                      Q e o j d ∧
                    Profile.IntrinsicSum Q d j i
```

### `branch_first`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `i`, 10. **`w`** (`Joint.rw_marked`), 11. **`hi`** (`Joint.rc_count`), 12. **`lt`** (`Joint.ro_less`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.IntrinsicSum`, `branch_lower`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.an_group`, `Joint.an_swap`, `Joint.ra_origin`, `Joint.rc_cases`, `Joint.rc_null`, `Joint.rc_succ`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists`, `Exists.casesOn`, `False.elim`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `LocalBook.SameRow`
- **Shortest path**  `complexity_return` → `branch_binary` → `branch_first`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f i : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o i →
      Joint.ro_less
          Q e o i e →
        LocalBook.SameRow Q i o
```

### `branch_join`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `m`, 11. **`w`** (`Joint.rw_marked`), 12. **`hd`** (`Joint.rc_count`), 13. **`nz`** (`Not`), 14. **`dd`** (`Profile.IntrinsicSum`), 15. `A`, 16. `B`, 17. `C`, 18. **`cover`** (`forall`), 19. **`apart`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_add`, `branch_cut`, `branch_lower`, `branch_shift`, `Joint.ag_laws.cancel`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.ro_lt_rows`, `Joint.ro_trans`, `Joint.roc_gap`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_count` → `branch_join`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d m : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      ¬LocalBook.SameRow Q d o →
        Profile.IntrinsicSum Q d d m →
          ∀ {A B C : X → Prop},
            (∀ (x : X), C x ↔ A x ∨ B x) →
              (∀ (x y : X), A x → B y → ¬LocalBook.SameRow Q x y) →
                have indexed := fun d A =>
                  ∃ R,
                    (∀ (i : X),
                        Joint.rc_count
                            Q e o i →
                          Joint.ro_less
                              Q e o i d →
                            ∃ a, R i a) ∧
                      (∀ (a : X), A a ↔ ∃ i, R i a) ∧
                        ∀ (i a : X),
                          R i a →
                            Joint.rc_count
                                Q e o i ∧
                              Joint.ro_less
                                  Q e o i d ∧
                                ∀ (j b : X),
                                  R j b →
                                    (LocalBook.SameRow Q i j ↔
                                      LocalBook.SameRow Q a b);
                indexed d A → indexed d B → indexed m C
```

### `branch_partition`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `x`, 11. `m`, 12. **`w`** (`Joint.rw_marked`), 13. **`hd`** (`Joint.rc_count`), 14. **`dd`** (`Profile.IntrinsicSum`), 15. **`ax`** (`OrbitPlane.Aligned`), 16. **`live`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `SameViews`, `branch_other`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_zero`, `Joint.an_unique`, `Joint.rpow_add`, `Joint.rpow_add_iff`, `Joint.rpow_congr`, `Joint.rpow_move`, `Joint.rpow_total`, `Joint.rr_root`, `Joint.rr_square_split`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_count` → `branch_partition`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d x m : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      Profile.IntrinsicSum Q d d m →
        OrbitPlane.Aligned Q e x →
          ¬LocalBook.SameRow Q x o →
            have over := fun k y a =>
              OrbitPlane.Aligned Q e a ∧
                Joint.rpow_at
                  Q e o a k y;
            ∃ p q,
              OrbitPlane.Aligned Q e p ∧
                ¬LocalBook.SameRow Q p o ∧
                  OrbitPlane.Aligned Q e q ∧
                    ¬LocalBook.SameRow Q q o ∧
                      (∀ (a : X), over m x a ↔ over d p a ∨ over d q a) ∧
                        ∀ (a b : X),
                          over d p a → over d q b → ¬LocalBook.SameRow Q a b
```

### `branch_count`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. **`w`** (`Joint.rw_marked`), 13. **`two`** (`Profile.IntrinsicSum`), 14. **`power`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_add`, `branch_count_row`, `branch_first`, `branch_join`, `branch_partition`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_along`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_trans`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.ro_lt_rows`, `Joint.ro_pos_iff`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.ro_rise`, `Joint.ro_unit`, `Joint.rpow_congr`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_one`, `Joint.rpow_positive`, `Joint.rpow_succ`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_count`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        have indexed := fun d A =>
          ∃ R,
            (∀ (i : X),
                Joint.rc_count
                    Q e o i →
                  Joint.ro_less
                      Q e o i d →
                    ∃ a, R i a) ∧
              (∀ (a : X), A a ↔ ∃ i, R i a) ∧
                ∀ (i a : X),
                  R i a →
                    Joint.rc_count
                        Q e o i ∧
                      Joint.ro_less
                          Q e o i d ∧
                        ∀ (j b : X),
                          R j b →
                            (LocalBook.SameRow Q i j ↔
                              LocalBook.SameRow Q a b);
        Joint.rc_count
            Q e o d ∧
          ¬LocalBook.SameRow Q d o ∧
            ∀ (x : X),
              OrbitPlane.Aligned Q e x →
                ¬LocalBook.SameRow Q x o →
                  indexed d fun a =>
                    OrbitPlane.Aligned Q e a ∧
                      Joint.rpow_at
                        Q e o a d x
```

### `branch_diag_square`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `u`, 11. `x`, 12. `p`, 13. **`w`** (`Joint.rw_marked`), 14. **`aa`** (`Joint.am_mul`), 15. **`ha`** (`Joint.ap_value`), 16. **`hx`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `OrbitPlane.Aligned`, `Joint.ad_axis`, `Joint.am_closed`, `Joint.am_move`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_star`, `Joint.am_star_total`, `Joint.am_total`, `Joint.am_unit`, `Joint.ap_scalar`, `Joint.ap_unique`, `Joint.aq_norm`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`
- **Statement dependencies**  `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_calibration` → `branch_diag_square`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a u x p : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_mul
        Q e o a a x →
      Joint.ap_value
          Q e o a a p →
        Joint.ap_value
            Q e o x x u →
          Joint.am_mul
            Q e o p p u
```

### `branch_diag_step`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `u`, 12. `v`, 13. `x`, 14. `y`, 15. `p`, 16. `q`, 17. **`w`** (`Joint.rw_marked`), 18. **`aa`** (`Joint.am_mul`), 19. **`bb`** (`Joint.am_mul`), 20. **`ha`** (`Joint.ap_value`), 21. **`hb`** (`Joint.ap_value`), 22. **`hx`** (`Joint.ap_value`), 23. **`hy`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.left`, `And.right`, `Profile.IntrinsicSum`, `branch_diag_square`, `Joint.am_congr`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_trans`, `Joint.ro_diag`, `Joint.ro_proper`, `Joint.rr_square_split`, `Iff.intro`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_diagonal` → `branch_diag_step`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b u v x y p q : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_mul
        Q e o a a x →
      Joint.am_mul
          Q e o b b y →
        Joint.ap_value
            Q e o a a p →
          Joint.ap_value
              Q e o b b q →
            Joint.ap_value
                Q e o x x u →
              Joint.ap_value
                  Q e o y y v →
                (LocalBook.SameRow Q p q ↔
                  LocalBook.SameRow Q u v)
```

### `branch_diagonal`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. **`w`** (`Joint.rw_marked`), 13. **`two`** (`Profile.IntrinsicSum`), 14. **`power`** (`Joint.rpow_at`), 15. `a`, 16. `b`, 17. `x`, 18. `y`, 19. `p`, 20. `q`, 21. `u`, 22. `v`, 23. **`a`** (`OrbitPlane.Aligned`), 24. **`a`** (`OrbitPlane.Aligned`), 25. **`a`** (`Joint.rpow_at`), 26. **`a`** (`Joint.rpow_at`), 27. **`a`** (`Joint.ap_value`), 28. **`a`** (`Joint.ap_value`), 29. **`a`** (`Joint.ap_value`), 30. **`a`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `branch_count`, `branch_diag_step`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_trans`, `Joint.an_group`, `Joint.ap_compat`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_add_iff`, `Joint.rpow_congr`, `Joint.rpow_induct`, `Joint.rpow_one`, `Joint.rpow_total`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.trans`, `Not`
- **Statement dependencies**  `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.ap_value`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_diagonal`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        ∀ (a b x y p q u v : X),
          OrbitPlane.Aligned Q e a →
            OrbitPlane.Aligned Q e b →
              Joint.rpow_at
                  Q e o a d x →
                Joint.rpow_at
                    Q e o b d y →
                  Joint.ap_value
                      Q e o a a p →
                    Joint.ap_value
                        Q e o b b q →
                      Joint.ap_value
                          Q e o x x u →
                        Joint.ap_value
                            Q e o y y v →
                          (LocalBook.SameRow Q p q ↔
                            LocalBook.SameRow Q u v)
```

### `branch_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. `a`, 12. `b`, 13. `c`, 14. **`w`** (`Joint.rw_marked`), 15. **`s`** (`SameViews`), 16. **`ea`** (`forall`), 17. **`eb`** (`forall`), 18. **`ba`** (`Joint.am_mul`), 19. `t`
- **Proof dependencies beyond the statement**  `And`, `And.left`, `Profile.Bridge`, `repeat_paired`, `views_paired`, `views_reverse`, `views_row`, `views_through`, `Joint.am_congr`, `Joint.am_of`, `Joint.am_refl`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.trans`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_diagonal_product` → `branch_product`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f a b c : X},
  Joint.rw_marked
      Q e o f M D P →
    SameViews
        Q S →
      (∀ (t : X), R e t ↔ Q a t) →
        (∀ (t : X), S e t ↔ Q b t) →
          Joint.am_mul
              Q e o b a c →
            ∀ (t : X),
              ReadThrough
                  Q R S e t ↔
                Q c t
```

### `branch_local`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. **`w`** (`Joint.rw_marked`), 11. **`axis`** (`Contact.A`), 12. **`live`** (`Not`), 13. `T`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_empty`, `branch_product`, `branch_scale`, `branch_square`, `views_through`, `Joint.am_mul`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.inl`, `Or.resolve_right`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_composition` → `branch_lift` → `branch_local`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x : X},
  Joint.rw_marked
      Q e o f M D P →
    Contact.A Q e x →
      ¬Concise.NativeIncidencePlane.Origin Q x →
        ∀ (T : X → X → Prop),
          ((SameViews
                  Q T ∨
                ∀ (i j : X), ¬T i j) ∧
              ∀ (S : X → X → Prop),
                SameViews
                    Q S →
                  ∀ (i : X),
                    Contact.A Q e i →
                      (S x i ↔
                        ReadThrough
                          Q T
                          (ReadThrough
                            Q S T)
                          e i)) ↔
            SameViews
                Q T ∧
              ∀ (i : X),
                ReadThrough
                    Q T T e i ↔
                  Q x i
```

### `branch_feedback`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `t`, 10. **`w`** (`Joint.rw_marked`), 11. **`two`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_local`, `branch_product`, `branch_scale`, `repeat_paired`, `views_paired`, `views_product`, `Joint.ad_axis`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_of`, `Joint.am_refl`, `Joint.am_total`, `Joint.an_group`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.rpow_add_iff`, `Joint.rpow_base`, `Joint.rpow_one`, `Joint.rpow_product`, `Joint.rpow_total`, `Joint.rpow_unique`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_extract` → `branch_feedback`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            (∀ (i : X), T e i ↔ Q a i) ∧
              Joint.rpow_at
                Q e o a d x;
      have returns := fun x T =>
        (SameViews
              Q T ∨
            ∀ (i j : X), ¬T i j) ∧
          ∀ (S : X → X → Prop),
            SameViews
                Q S →
              ∀ (i : X),
                Contact.A Q e i →
                  (S x i ↔
                    ReadThrough
                      Q T
                      (ReadThrough
                        Q S T)
                      e i);
      (∀ (x : X) (T : X → X → Prop),
          stage e x T ↔
            SameViews
                Q T ∧
              ∀ (i : X), T e i ↔ Q x i) ∧
        (∀ (x : X),
            Contact.A Q e x →
              ¬Concise.NativeIncidencePlane.Origin Q x → ∀ (T : X → X → Prop), stage t x T ↔ returns x T) ∧
          ∀ (d m : X),
            Joint.rc_count
                Q e o d →
              Profile.IntrinsicSum Q d d m →
                ∀ (x : X) (T : X → X → Prop),
                  stage m x T ↔
                    SameViews
                        Q T ∧
                      stage d x
                        (ReadThrough
                          Q T T)
```

### `branch_realize`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `d`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`nz`** (`Not`), 14. **`live`** (`Not`), 15. **`ha`** (`OrbitPlane.Aligned`), 16. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `Profile.IntrinsicSum`, `repeat_paired`, `views_table`, `Joint.am_mul`, `Joint.am_zero`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.rpow_cases`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.mpr`, `Or`, `Or.casesOn`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `OrbitPlane.Aligned`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_context_count` → `branch_tables` → `branch_realize`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a d x : X},
  Joint.rw_marked
      Q e o f M D P →
    ¬LocalBook.SameRow Q d o →
      ¬LocalBook.SameRow Q x o →
        OrbitPlane.Aligned Q e a →
          Joint.rpow_at
              Q e o a d x →
            ∃ T,
              SameViews
                  Q T ∧
                ∀ (i : X), T e i ↔ Q a i
```

### `branch_tables`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. `x`, 13. **`w`** (`Joint.rw_marked`), 14. **`two`** (`Profile.IntrinsicSum`), 15. **`power`** (`Joint.rpow_at`), 16. **`axis`** (`Contact.A`), 17. **`live`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_count`, `branch_realize`, `branch_same_scale`, `frame_direction`, `repeat_paired`, `views_paired`, `Joint.ad_axis`, `Joint.am_is_zero`, `Joint.am_of`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_context_count` → `branch_tables`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t x : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        Contact.A Q e x →
          ¬Concise.NativeIncidencePlane.Origin Q x →
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  (∀ (i : X), T e i ↔ Q a i) ∧
                    Joint.rpow_at
                      Q e o a d x;
            ∃ I,
              (∀ (i : X),
                  Joint.rc_count
                      Q e o i →
                    Joint.ro_less
                        Q e o i d →
                      ∃ T, I i T) ∧
                (∀ (T : X → X → Prop), stage d x T ↔ ∃ i, I i T) ∧
                  ∀ (i : X) (T : X → X → Prop),
                    I i T →
                      Joint.rc_count
                          Q e o i ∧
                        Joint.ro_less
                            Q e o i d ∧
                          ∀ (j : X) (U : X → X → Prop),
                            I j U →
                              (LocalBook.SameRow Q i j ↔
                                ∀ (s t : X), T s t ↔ U s t)
```

### `branch_self`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `d`, 11. `n`, 12. `t`, 13. `x`, 14. **`w`** (`Joint.rw_marked`), 15. **`ee`** (`other`), 16. **`two`** (`Profile.IntrinsicSum`), 17. **`power`** (`Joint.rpow_at`), 18. **`ha`** (`OrbitPlane.Aligned`), 19. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `branch_diagonal`, `branch_entry`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_unit`, `Joint.ap_compat`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.ap_value`, `Joint.rc_count`, `Joint.rc_induct`, `Joint.rpow_count`, `Joint.rpow_null`, `Joint.rpow_succ`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.rpow_at`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_growth` → `branch_self`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a d n t x : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Profile.IntrinsicSum Q e e t →
        Joint.rpow_at
            Q e o t n d →
          OrbitPlane.Aligned Q e a →
            Joint.rpow_at
                Q e o a d x →
              (Q a a ↔ Q x x)
```

### `branch_lift`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`r`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_identify`, `branch_local`, `branch_same_scale`, `branch_scale`, `frame_direction`, `views_product`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_refl`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_composition` → `branch_lift`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        have returns := fun x T =>
          (SameViews
                Q T ∨
              ∀ (i j : X), ¬T i j) ∧
            ∀ (S : X → X → Prop),
              SameViews
                  Q S →
                ∀ (i : X),
                  Contact.A Q e i →
                    (S x i ↔
                      ReadThrough
                        Q T
                        (ReadThrough
                          Q S T)
                        e i);
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        ∃ x,
          Contact.A Q e x ∧
            ¬Concise.NativeIncidencePlane.Origin Q x ∧
              (∀ (i : X), R e i ↔ Q x i) ∧ ∀ (T : X → X → Prop), returns x T ↔ root R T
```

### `branch_mixed`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `T`, 9. `K`, 10. `e`, 11. `o`, 12. `f`, 13. `x`, 14. **`w`** (`Joint.rw_marked`), 15. **`row`** (`forall`), 16. **`r`** (`SameViews`), 17. **`ex`** (`forall`), 18. **`live`** (`Not`), 19. **`s`** (`SameViews`), 20. **`ss`** (`forall`), 21. **`h`** (`SameViews`), 22. **`tt`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `branch_compact`, `branch_product`, `branch_same_scale`, `branch_scale`, `views_product`, `views_through`, `Joint.ad_axis`, `Joint.ad_right`, `Joint.ag_laws.inverse`, `Joint.am_cancel`, `Joint.am_is_zero`, `Joint.am_mul`, `Joint.am_rev`, `Joint.am_total`, `Joint.am_trans`, `Joint.am_zero`, `Joint.am_zero_left`, `Joint.an_fixed`, `Joint.an_group`, `Joint.an_unique`, `Joint.pmx_map`, `Joint.rr_square_split`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Concise.NativeIncidencePlane.Origin`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_composition` → `branch_mixed`

```lean
∀ {X : Type} {Q M D P R S T : X → X → Prop} {K : X → X → X → Prop} {e o f x : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (t u : X),
        Profile.IntrinsicSum Q t u o ↔
          ∀ (x : X),
            State.Links
                K t x ↔
              Q u x) →
      SameViews
          Q R →
        (∀ (i : X), R e i ↔ Q x i) →
          ¬Concise.NativeIncidencePlane.Origin Q x →
            SameViews
                Q S →
              (∀ (i j : X),
                  ReadThrough
                      Q S S i j ↔
                    R i j) →
                SameViews
                    Q T →
                  (∀ (i j : X),
                      ReadThrough
                          Q T T i j ↔
                        R i j) →
                    ((∀ (i j : X),
                          ReadThrough
                              Q S T i j ↔
                            R i j) ↔
                        ∀ (i j : X), S i j ↔ T i j) ∧
                      ((∀ (i j : X),
                          ReadThrough
                              Q S T i j ↔
                            ReadThrough
                              Q R
                              (State.Links
                                K)
                              i j) ↔
                        ¬∀ (i j : X), S i j ↔ T i j)
```

### `branch_path`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `t`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`two`** (`Profile.IntrinsicSum`), 13. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_add`, `branch_count_row`, `branch_feedback`, `branch_lift`, `frame_direction`, `repeat_paired`, `views_congr`, `views_table`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_is_zero`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_one`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_context_count` → `branch_path`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f t : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Profile.IntrinsicSum Q e e t →
        (∀ (x : X),
            Contact.A Q e x →
              ∃ T,
                (SameViews
                      Q T ∨
                    ∀ (i j : X), ¬T i j) ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      ∀ (i : X),
                        Contact.A Q e i →
                          (S x i ↔
                            ReadThrough
                              Q T
                              (ReadThrough
                                Q S T)
                              e i)) →
          have stage := fun d x T =>
            SameViews
                Q T ∧
              ∃ a,
                (∀ (i : X), T e i ↔ Q a i) ∧
                  Joint.rpow_at
                    Q e o a d x;
          (∀ (d m : X),
              Joint.rc_count
                  Q e o d →
                Profile.IntrinsicSum Q d d m →
                  ∀ (x : X) (R : X → X → Prop),
                    stage d x R ↔
                      ∃ T,
                        stage m x T ∧
                          ∀ (i j : X),
                            ReadThrough
                                Q T T i j ↔
                              R i j) ∧
            ∀ (n d : X),
              Joint.rpow_at
                  Q e o t n d →
                ∀ (x : X), Contact.A Q e x → ¬Concise.NativeIncidencePlane.Origin Q x → ∃ T, stage d x T
```

### `branch_obstruction`

- **Outer binders**  1. `X`, 2. `Q`, 3. `K`, 4. `e`, 5. **`ee`** (`other`), 6. **`miss`** (`Not`), 7. **`k`** (`SameViews`), 8. **`kk`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.right`, `views_self`, `views_through`, `Exists.casesOn`, `False`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_composition` → `branch_obstruction`

```lean
∀ {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop} {e : X},
  Q e e →
    ¬State.Links
          K e e →
      SameViews
          Q
          (State.Links
            K) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          have root := fun R T =>
            SameViews
                Q T ∧
              ∀ (i j : X),
                ReadThrough
                    Q T T i j ↔
                  R i j;
          ¬∃ F,
              (∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    root R (F R)) ∧
                ∀ (R S T : X → X → Prop),
                  SameViews
                      Q R →
                    SameViews
                        Q S →
                      SameViews
                          Q T →
                        (∀ (i j : X),
                            ReadThrough
                                Q R S i j ↔
                              T i j) →
                          ∀ (i j : X),
                            ReadThrough
                                Q (F R) (F S) i j ↔
                              F T i j
```

### `branch_composition`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`miss`** (`Not`), 13. **`row`** (`forall`), 14. **`kk`** (`forall`), 15. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_alternatives`, `branch_compact`, `branch_lift`, `branch_mixed`, `branch_obstruction`, `Joint.am_mul`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_composition`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ¬State.Links
            K e e →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            (∀ (x : X),
                Contact.A Q e x →
                  ∃ T,
                    (SameViews
                          Q T ∨
                        ∀ (i j : X), ¬T i j) ∧
                      ∀ (S : X → X → Prop),
                        SameViews
                            Q S →
                          ∀ (i : X),
                            Contact.A Q e i →
                              (S x i ↔
                                ReadThrough
                                  Q T
                                  (ReadThrough
                                    Q S T)
                                  e i)) →
              have root := fun R T =>
                SameViews
                    Q T ∧
                  ∀ (i j : X),
                    ReadThrough
                        Q T T i j ↔
                      R i j;
              (∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    (∃ S T,
                        root R S ∧
                          root R T ∧
                            (¬∀ (i j : X), S i j ↔ T i j) ∧
                              ∀ (U : X → X → Prop),
                                root R U → (∀ (i j : X), S i j ↔ U i j) ∨ ∀ (i j : X), T i j ↔ U i j) ∧
                      ∀ (S T : X → X → Prop),
                        root R S →
                          root R T →
                            ((∀ (i j : X),
                                  ReadThrough
                                      Q S T i j ↔
                                    R i j) ↔
                                ∀ (i j : X), S i j ↔ T i j) ∧
                              ((∀ (i j : X),
                                  ReadThrough
                                      Q S T i j ↔
                                    ReadThrough
                                      Q R
                                      (State.Links
                                        K)
                                      i j) ↔
                                ¬∀ (i j : X), S i j ↔ T i j)) ∧
                ¬∃ F,
                    (∀ (R : X → X → Prop),
                        SameViews
                            Q R →
                          root R (F R)) ∧
                      ∀ (R S T : X → X → Prop),
                        SameViews
                            Q R →
                          SameViews
                              Q S →
                            SameViews
                                Q T →
                              (∀ (i j : X),
                                  ReadThrough
                                      Q R S i j ↔
                                    T i j) →
                                ∀ (i j : X),
                                  ReadThrough
                                      Q (F R) (F S) i j ↔
                                    F T i j
```

### `branch_growth`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_add`, `branch_count`, `branch_diagonal`, `branch_feedback`, `branch_path`, `branch_self`, `branch_tables`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.roc_gap`, `Joint.roc_next`, `Joint.rpow_succ`, `Joint.rpow_total`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_growth`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        ∃ t,
          Profile.IntrinsicSum Q e e t ∧
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  (∀ (i : X), T e i ↔ Q a i) ∧
                    Joint.rpow_at
                      Q e o a d x;
            have returns := fun x T =>
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i);
            (∀ (x : X) (T : X → X → Prop),
                stage e x T ↔
                  SameViews
                      Q T ∧
                    ∀ (i : X), T e i ↔ Q x i) ∧
              (∀ (x : X),
                  Contact.A Q e x →
                    ¬Concise.NativeIncidencePlane.Origin Q x →
                      ∀ (T : X → X → Prop), stage t x T ↔ returns x T) ∧
                (∀ (d m : X),
                    Joint.rc_count
                        Q e o d →
                      Profile.IntrinsicSum Q d d m →
                        ∀ (x : X) (T : X → X → Prop),
                          stage m x T ↔
                            SameViews
                                Q T ∧
                              stage d x
                                (ReadThrough
                                  Q T T)) ∧
                  (∀ (d m : X),
                      Joint.rc_count
                          Q e o d →
                        Profile.IntrinsicSum Q d d m →
                          ∀ (x : X) (R : X → X → Prop),
                            stage d x R ↔
                              ∃ T,
                                stage m x T ∧
                                  ∀ (i j : X),
                                    ReadThrough
                                        Q T T i j ↔
                                      R i j) ∧
                    Joint.rc_count
                        Q e o o ∧
                      ∀ (n : X),
                        Joint.rc_count
                            Q e o n →
                          ∃ d,
                            Joint.rpow_at
                                Q e o t n d ∧
                              Joint.rc_count
                                  Q e o d ∧
                                ¬LocalBook.SameRow Q d o ∧
                                  (∀ (m : X),
                                      Joint.rpow_at
                                          Q e o t n m →
                                        LocalBook.SameRow Q m d) ∧
                                    (∃ j m,
                                        Profile.IntrinsicSum Q n e
                                            j ∧
                                          Joint.rc_count
                                              Q e o j ∧
                                            Joint.ro_less
                                                Q e o n j ∧
                                              Joint.rpow_at
                                                  Q e o t j m ∧
                                                Profile.IntrinsicSum
                                                    Q d d m ∧
                                                  Joint.ro_less
                                                    Q e o d m) ∧
                                      (∀ (a b x y p q u v : X),
                                          OrbitPlane.Aligned
                                              Q e a →
                                            OrbitPlane.Aligned
                                                Q e b →
                                              Joint.rpow_at
                                                  Q e o a d x →
                                                Joint.rpow_at
                                                    Q e o b d y →
                                                  Joint.ap_value
                                                      Q e o a a p →
                                                    Joint.ap_value
                                                        Q e o b b q →
                                                      Joint.ap_value
                                                          Q e o x x u →
                                                        Joint.ap_value
                                                            Q e o y y v →
                                                          (LocalBook.SameRow Q
                                                              p q ↔
                                                            LocalBook.SameRow Q
                                                              u v)) ∧
                                        (∀ (a x : X),
                                            OrbitPlane.Aligned
                                                Q e a →
                                              Joint.rpow_at
                                                  Q e o a d x →
                                                (Q a a ↔ Q x x)) ∧
                                          ∀ (x : X),
                                            Contact.A Q e x →
                                              ¬Concise.NativeIncidencePlane.Origin Q x →
                                                (∃ T, stage d x T) ∧
                                                  ∃ I,
                                                    (∀ (i : X),
                                                        Joint.rc_count
                                                            Q e o i →
                                                          Joint.ro_less
                                                              Q e o i d →
                                                            ∃ T, I i T) ∧
                                                      (∀ (T : X → X → Prop), stage d x T ↔ ∃ i, I i T) ∧
                                                        ∀ (i : X) (T : X → X → Prop),
                                                          I i T →
                                                            Joint.rc_count
                                                                Q e o i ∧
                                                              Joint.ro_less
                                                                  Q e o i d ∧
                                                                ∀ (j : X) (U : X → X → Prop),
                                                                  I j U →
                                                                    (LocalBook.SameRow
                                                                        Q i j ↔
                                                                      ∀ (s t : X), T s t ↔ U s t)
```

### `branch_reverse_value`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `u`, 11. `v`, 12. `x`, 13. `y`, 14. **`w`** (`Joint.rw_marked`), 15. **`xu`** (`Exists`), 16. **`yv`** (`Exists`), 17. **`xy`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_star_rev`, `Joint.am_total`, `Joint.an_group`, `Joint.ap_compat`, `Joint.ap_formula`, `Joint.ap_unique`, `Joint.aq_comm`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_mirror` → `branch_reverse_value`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a u v x y : X},
  Joint.rw_marked
      Q e o f M D P →
    (∃ a b c d r s,
        Joint.am_star
            Q e o a c ∧
          Joint.am_star
              Q e o b d ∧
            Joint.am_mul
                Q e o b f r ∧
              Profile.IntrinsicSum Q a r x ∧
                Joint.am_mul
                    Q e o d f s ∧
                  Profile.IntrinsicSum Q c s u) →
      (∃ a b c d r s,
          Joint.am_star
              Q e o a c ∧
            Joint.am_star
                Q e o b d ∧
              Joint.am_mul
                  Q e o b f r ∧
                Profile.IntrinsicSum Q a r y ∧
                  Joint.am_mul
                      Q e o d f s ∧
                    Profile.IntrinsicSum Q c s v) →
        Joint.ap_value
            Q e o x y a →
          Joint.ap_value
            Q e o v u a
```

### `branch_mirror`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`k`** (`forall`), 14. **`l`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `ReadThrough`, `branch_entry`, `branch_identify`, `branch_level`, `branch_reverse_value`, `Joint.ac_recip`, `Joint.ac_shift`, `Joint.ag_laws.reversible`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_star_move`, `Joint.am_star_one`, `Joint.am_star_rev`, `Joint.am_star_total`, `Joint.am_star_zero`, `Joint.am_total`, `Joint.am_zero_left`, `Joint.an_group`, `Joint.ap_value`, `Joint.av_coordinates`, `Joint.pmx_map`, `Joint.ra_origin`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `SameViews`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.am_mul`, `Joint.am_star`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_mirror`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x y z : X),
          K x y z ↔
            Joint.ac_compact
              Q e o x y z) →
        (∀ (x y z : X),
            L x y z ↔
              Joint.ac_partner
                Q e o x y z) →
          have J := fun x u =>
            ∃ a b c d r s,
              Joint.am_star
                  Q e o a c ∧
                Joint.am_star
                    Q e o b d ∧
                  Joint.am_mul
                      Q e o b f r ∧
                    Profile.IntrinsicSum Q a r x ∧
                      Joint.am_mul
                          Q e o d f s ∧
                        Profile.IntrinsicSum Q c s u;
          J e e ∧
            J o o ∧
              J f f ∧
                (∀ (x : X), ∃ u, J x u) ∧
                  (∀ (x u : X), J x u → J u x) ∧
                    (∀ (a : X),
                        OrbitPlane.Aligned Q e a →
                          ∀ (b : X),
                            J a b ↔
                              Joint.am_star
                                Q e o a b) ∧
                      ∀ (x y u v : X),
                        J x u →
                          J y v →
                            (LocalBook.SameRow Q x y ↔
                                LocalBook.SameRow Q u v) ∧
                              (Q x y ↔ Q u v) ∧
                                (∀ (z : X), K x y z ↔ K v u z) ∧
                                  (∀ (z : X), L x y z ↔ L v u z) ∧
                                    ∀ (R : X → X → Prop),
                                      SameViews
                                          Q R →
                                        (R x y ↔ R v u)
```

### `branch_action`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`ea`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_identify`, `branch_scale`, `Joint.ad_axis`, `Joint.am_along`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_rev`, `Joint.ra_origin`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `OrbitPlane.Aligned`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_agree` → `branch_action`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f a : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (t : X), R e t ↔ Q a t) →
          OrbitPlane.Aligned Q e a ∧
            ¬LocalBook.SameRow Q a o ∧
              ∀ (x y : X),
                (∀ (i : X), R x i ↔ Q y i) ↔
                  Joint.am_mul
                    Q e o a x y
```

### `branch_transpose`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. `b`, 12. **`w`** (`Joint.rw_marked`), 13. **`r`** (`SameViews`), 14. **`ea`** (`forall`), 15. **`ab`** (`Joint.am_star`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `Profile.Bridge`, `repeat_paired`, `views_congr`, `views_paired`, `views_reverse`, `views_row`, `views_transpose`, `Joint.am_adjoint`, `Joint.am_mul`, `Joint.am_of`, `Joint.am_one_right`, `Joint.am_star_axis`, `Joint.am_star_rev`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.trans`
- **Statement dependencies**  `And`, `SameViews`, `Joint.am_star`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_transport` → `branch_transpose`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f a b : X},
  Joint.rw_marked
      Q e o f M D P →
    SameViews
        Q R →
      (∀ (t : X), R e t ↔ Q a t) →
        Joint.am_star
            Q e o a b →
          (SameViews
              Q fun i j => R j i) ∧
            ∀ (t : X), R t e ↔ Q b t
```

### `branch_symmetric`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`ea`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `OrbitPlane.Aligned`, `branch_action`, `branch_same_scale`, `branch_transpose`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_congr`, `Joint.am_star_move`, `Joint.am_star_total`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.trans`, `Not`
- **Statement dependencies**  `SameViews`, `Joint.am_star`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_agree` → `branch_symmetric`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f a : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (t : X), R e t ↔ Q a t) →
          ((∀ (i j : X), R i j ↔ R j i) ↔
            Joint.am_star
              Q e o a a)
```

### `branch_hit`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`ea`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `OrbitPlane.Aligned`, `ReadThrough`, `branch_action`, `branch_level`, `Joint.ad_axis`, `Joint.am_adjoint`, `Joint.am_compose`, `Joint.am_congr`, `Joint.am_inverse`, `Joint.am_mul`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_star`, `Joint.am_zero`, `Joint.ap_value`, `Joint.ls_inverse`, `Joint.ro_diag`, `Joint.ro_quot`, `Joint.ro_transport`, `Joint.ro_unit`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`, `Or.inl`
- **Statement dependencies**  `SameViews`, `Joint.ro_real_square`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_agree` → `branch_hit`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f a : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (t : X), R e t ↔ Q a t) →
          ((∃ z, R z z) ↔
            Joint.ro_real_square
              Q e o a)
```

### `branch_real_neg`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. **`w`** (`Joint.rw_marked`), 12. **`ha`** (`Joint.am_star`), 13. **`ab`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `Joint.ac_star_product`, `Joint.ag_laws.inverse`, `Joint.am_mul`, `Joint.an_group`, `Joint.an_left`, `Joint.an_self`, `Exists`, `Exists.casesOn`, `Iff.mpr`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.am_star`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_calibration` → `branch_regular` → `branch_real_neg`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_star
        Q e o a a →
      Profile.IntrinsicSum Q a b o →
        Joint.am_star
          Q e o b b
```

### `branch_real_square`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `x`, 11. **`w`** (`Joint.rw_marked`), 12. **`aa`** (`Joint.am_mul`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `branch_real_neg`, `Joint.am_star_move`, `Joint.rr_square_split`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Joint.am_mul`, `Joint.am_star`, `Joint.ro_real_square`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_separation` → `branch_next_symmetry` → `branch_real_square`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_mul
        Q e o a a x →
      (Joint.am_star
          Q e o a a ↔
        Joint.ro_real_square
          Q e o x)
```

### `branch_real_root`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. **`w`** (`Joint.rw_marked`), 11. **`hx`** (`Joint.ro_real_square`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `Joint.ag_laws.inverse`, `Joint.am_one_left`, `Joint.am_star`, `Joint.an_group`, `Joint.an_left`, `Joint.rr_sign`, `Joint.rr_square_product`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`, `Or`, `Or.casesOn`
- **Statement dependencies**  `And`, `Joint.am_mul`, `Joint.ro_real_square`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_compatible` → `branch_continue` → `branch_real_root`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ro_real_square
        Q e o x →
      ∃ a,
        Joint.ro_real_square
            Q e o a ∧
          Joint.am_mul
            Q e o a a x
```

### `branch_real_power`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `d`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`ha`** (`Joint.am_star`), 14. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `Joint.ac_star_product`, `Joint.am_mul`, `Joint.am_rev`, `Joint.am_star_move`, `Joint.am_star_one`, `Joint.rpow_induct`, `LocalBook.SameRow`
- **Statement dependencies**  `Joint.am_star`, `Joint.rpow_at`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_fixed` → `branch_real_power`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a d x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_star
        Q e o a a →
      Joint.rpow_at
          Q e o a d x →
        Joint.am_star
          Q e o x x
```

### `branch_real_depth`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. **`w`** (`Joint.rw_marked`), 13. **`two`** (`Profile.IntrinsicSum`), 14. **`power`** (`Joint.rpow_at`), 15. `x`, 16. **`a`** (`Joint.ro_real_square`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_real_root`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_axis`, `Joint.an_group`, `Joint.ro_self`, `Joint.rpow_add`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_one`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.ro_real_square`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_fixed` → `branch_real_depth`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        ∀ (x : X),
          Joint.ro_real_square
              Q e o x →
            ∃ a,
              Joint.ro_real_square
                  Q e o a ∧
                Joint.rpow_at
                  Q e o a d x
```

### `branch_real_pair`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `d`, 12. `n`, 13. `t`, 14. `x`, 15. **`w`** (`Joint.rw_marked`), 16. **`two`** (`Profile.IntrinsicSum`), 17. **`power`** (`Joint.rpow_at`), 18. **`ax`** (`Joint.rpow_at`), 19. **`bx`** (`Joint.rpow_at`), 20. **`ha`** (`Joint.am_star`), 21. **`hb`** (`Joint.am_star`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `OrbitPlane.Aligned`, `branch_diagonal`, `Joint.ad_axis`, `Joint.am_closed`, `Joint.am_move`, `Joint.am_mul`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_total`, `Joint.am_unit`, `Joint.ap_scalar`, `Joint.ap_total`, `Joint.ap_value`, `Joint.aq_norm`, `Joint.rr_square_split`, `Exists`, `Exists.casesOn`, `Iff.mpr`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.am_star`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Or`
- **Shortest path**  `complexity_return` → `branch_minimal` → `branch_family` → `branch_real_pair`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b d n t x : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        Joint.rpow_at
            Q e o a d x →
          Joint.rpow_at
              Q e o b d x →
            Joint.am_star
                Q e o a a →
              Joint.am_star
                  Q e o b b →
                LocalBook.SameRow Q a b ∨
                  Profile.IntrinsicSum Q a b o
```

### `branch_even`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `d`, 11. `x`, 12. `m`, 13. **`w`** (`Joint.rw_marked`), 14. **`hd`** (`Joint.rc_count`), 15. **`dd`** (`Profile.IntrinsicSum`), 16. **`live`** (`Not`), 17. **`ra`** (`OrbitPlane.Aligned`), 18. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_other`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_total`, `Joint.am_zero`, `Joint.rpow_add`, `Joint.rpow_add_iff`, `Joint.rpow_product`, `Joint.rpow_total`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.elim`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_fixed` → `branch_even`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a d x m : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.rc_count
        Q e o d →
      Profile.IntrinsicSum Q d d m →
        ¬LocalBook.SameRow Q a o →
          OrbitPlane.Aligned Q e a →
            Joint.rpow_at
                Q e o a m x →
              ∃ b T,
                Profile.IntrinsicSum Q a b o ∧
                  ¬LocalBook.SameRow Q a b ∧
                    Joint.rpow_at
                        Q e o b m x ∧
                      SameViews
                          Q T ∧
                        ∀ (i : X), T e i ↔ Q b i
```

### `branch_fixed`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `t`, 11. `x`, 12. `m`, 13. `j`, 14. **`w`** (`Joint.rw_marked`), 15. **`ee`** (`other`), 16. **`two`** (`Profile.IntrinsicSum`), 17. **`power`** (`Joint.rpow_at`), 18. **`hd`** (`Joint.rc_count`), 19. **`dd`** (`Profile.IntrinsicSum`), 20. **`live`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_count`, `branch_even`, `branch_hit`, `branch_real_depth`, `branch_real_neg`, `branch_real_pair`, `branch_real_power`, `branch_realize`, `branch_same_scale`, `branch_symmetric`, `Joint.am_mul`, `Joint.am_star`, `Joint.am_star_axis`, `Joint.an_unique`, `Joint.ro_less`, `Joint.ro_proper`, `Joint.ro_self`, `Joint.rpow_add_iff`, `Joint.rpow_total`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.rc_count`, `Joint.ro_real_square`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_fixed`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d t x m j : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Profile.IntrinsicSum Q e e t →
        Joint.rpow_at
            Q e o t j m →
          Joint.rc_count
              Q e o d →
            Profile.IntrinsicSum Q d d m →
              ¬LocalBook.SameRow Q x o →
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      (∀ (i : X), T e i ↔ Q a i) ∧
                        Joint.rpow_at
                          Q e o a d x;
                have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                have hit := fun T => ∃ z, T z z;
                ((∃ T, stage m x T ∧ fixed T) ↔
                    Joint.ro_real_square
                      Q e o x) ∧
                  (Joint.ro_real_square
                      Q e o x →
                    ∃ S T,
                      stage m x S ∧
                        stage m x T ∧
                          fixed S ∧
                            fixed T ∧
                              hit S ∧
                                ¬hit T ∧
                                  (¬∀ (i j : X), S i j ↔ T i j) ∧
                                    ∀ (V : X → X → Prop),
                                      stage m x V →
                                        (fixed V ↔
                                            (∀ (i j : X), S i j ↔ V i j) ∨ ∀ (i j : X), T i j ↔ V i j) ∧
                                          (hit V ↔ ∀ (i j : X), S i j ↔ V i j))
```

### `branch_star_power`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `d`, 12. `x`, 13. **`w`** (`Joint.rw_marked`), 14. **`ab`** (`Joint.am_star`), 15. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.ac_star_product`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_axis`, `Joint.am_star_move`, `Joint.am_star_one`, `Joint.am_star_rev`, `Joint.am_total`, `Joint.rpow_induct`, `Joint.rpow_null`, `Joint.rpow_succ`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`
- **Statement dependencies**  `And`, `Joint.am_star`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_stage_transpose` → `branch_star_power`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b d x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_star
        Q e o a b →
      Joint.rpow_at
          Q e o a d x →
        ∃ y,
          Joint.am_star
              Q e o x y ∧
            Joint.rpow_at
              Q e o b d y
```

### `branch_stage_transpose`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `OrbitPlane.Aligned`, `branch_action`, `branch_star_power`, `branch_transpose`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_star_congr`, `Joint.am_star_move`, `Joint.am_star_total`, `Joint.rpow_congr`, `Joint.rpow_move`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `SameViews`, `Joint.am_star`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_reflection` → `branch_stage_transpose`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            (∀ (i : X), T e i ↔ Q a i) ∧
              Joint.rpow_at
                Q e o a d x;
      ∀ (d x : X) (T : X → X → Prop),
        stage d x T →
          ∀ (y : X),
            (stage d y fun i j => T j i) ↔
              Joint.am_star
                Q e o x y
```

### `branch_reflection`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_count`, `branch_fixed`, `branch_hit`, `branch_path`, `branch_scale`, `branch_stage_transpose`, `branch_symmetric`, `frame_direction`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_is_zero`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.ro_less`, `Joint.rpow_succ`, `Joint.rpow_total`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_star`, `Joint.rc_count`, `Joint.ro_real_square`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_reflection`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              (∀ (i : X), T e i ↔ Q a i) ∧
                Joint.rpow_at
                  Q e o a d x;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        (∀ (d x : X) (T : X → X → Prop),
            stage d x T →
              ∀ (y : X),
                (stage d y fun i j => T j i) ↔
                  Joint.am_star
                    Q e o x y) ∧
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∃ x,
                (∀ (i : X), R e i ↔ Q x i) ∧
                  (fixed R ↔
                      Joint.am_star
                        Q e o x x) ∧
                    (hit R ↔
                        Joint.ro_real_square
                          Q e o x) ∧
                      ∀ (t : X),
                        Profile.IntrinsicSum Q e e t →
                          ∀ (n : X),
                            Joint.rc_count
                                Q e o n →
                              ∃ j m,
                                Profile.IntrinsicSum Q n e j ∧
                                  Joint.rpow_at
                                      Q e o t j m ∧
                                    (∃ T, stage m x T) ∧
                                      (∀ (T : X → X → Prop),
                                          stage m x T → ((stage m x fun i k => T k i) ↔ fixed R)) ∧
                                        ((∃ T, stage m x T ∧ fixed T) ↔ hit R) ∧
                                          (fixed R →
                                              ((∃ A,
                                                  (∀ (T U : X → X → Prop),
                                                      (∀ (i k : X), T i k ↔ U k i) → (A T ↔ A U)) ∧
                                                    ∃ T,
                                                      stage m x T ∧
                                                        A T ∧
                                                          ∀ (U : X → X → Prop),
                                                            stage m x U → A U → ∀ (i k : X), T i k ↔ U i k) ↔
                                                hit R)) ∧
                                            (hit R →
                                              ∃ S T,
                                                stage m x S ∧
                                                  stage m x T ∧
                                                    fixed S ∧
                                                      fixed T ∧
                                                        hit S ∧
                                                          ¬hit T ∧
                                                            (¬∀ (i j : X), S i j ↔ T i j) ∧
                                                              ∀ (V : X → X → Prop),
                                                                stage m x V →
                                                                  (fixed V ↔
                                                                      (∀ (i j : X), S i j ↔ V i j) ∨
                                                                        ∀ (i j : X), T i j ↔ V i j) ∧
                                                                    (hit V ↔ ∀ (i j : X), S i j ↔ V i j))
```

### `branch_root_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `T`, 8. `e`, 9. `o`, 10. `f`, 11. `a`, 12. `x`, 13. **`w`** (`Joint.rw_marked`), 14. **`ee`** (`other`), 15. **`r`** (`SameViews`), 16. **`ex`** (`forall`), 17. **`s`** (`SameViews`), 18. **`ea`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_product`, `branch_same_scale`, `views_product`, `views_through`, `Joint.am_refl`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_build` → `branch_root_scale`

```lean
∀ {X : Type} {Q M D P R T : X → X → Prop} {e o f a x : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (i : X), R e i ↔ Q x i) →
          SameViews
              Q T →
            (∀ (i : X), T e i ↔ Q a i) →
              ((∀ (i j : X),
                  ReadThrough
                      Q T T i j ↔
                    R i j) ↔
                Joint.am_mul
                  Q e o a a x)
```

### `branch_next_symmetry`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `T`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`s`** (`SameViews`), 15. **`root`** (`forall`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `branch_hit`, `branch_real_square`, `branch_root_scale`, `branch_scale`, `branch_symmetric`, `Joint.am_mul`, `Joint.am_star`, `Joint.ro_real_square`, `Exists.casesOn`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_separation` → `branch_next_symmetry`

```lean
∀ {X : Type} {Q M D P R T : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q T →
          (∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j) →
            ((∀ (i j : X), T i j ↔ T j i) ↔ ∃ z, R z z)
```

### `branch_continue`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`r`** (`SameViews`), 13. **`h`** (`Exists`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_real_root`, `branch_root_scale`, `branch_same_scale`, `branch_scale`, `branch_symmetric`, `repeat_paired`, `views_table`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_star`, `Joint.am_zero`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.ro_proper`, `Joint.ro_real_square`, `Joint.ro_self`, `Joint.rr_square_split`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`, `Or.casesOn`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compatible` → `branch_continue`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∃ z, R z z) →
          (∀ (i j : X), R i j ↔ R j i) ∧
            ∃ T,
              SameViews
                  Q T ∧
                (∃ z, T z z) ∧
                  (∀ (i j : X),
                      ReadThrough
                          Q T T i j ↔
                        R i j) ∧
                    ∀ (S : X → X → Prop),
                      SameViews
                          Q S →
                        (∀ (i j : X),
                            ReadThrough
                                Q S S i j ↔
                              R i j) →
                          ((∃ z, S z z) ↔ ∀ (i j : X), T i j ↔ S i j)
```

### `branch_support`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_continue`, `branch_next_symmetry`, `views_self`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_support`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
      have hit := fun T => ∃ z, T z z;
      have closed := fun C =>
        ∀ (R : X → X → Prop),
          C R →
            SameViews
                Q R ∧
              fixed R ∧ ∃ T, C T ∧ root R T;
      have Dg := fun R =>
        SameViews
            Q R ∧
          hit R;
      Dg Q ∧
        closed Dg ∧
          (∀ (R : X → X → Prop), Dg R ↔ ∃ C, closed C ∧ C R) ∧
            (∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (T : X → X → Prop), root R T → (fixed T ↔ hit R)) ∧
              ∀ (R : X → X → Prop),
                Dg R →
                  ∃ T,
                    Dg T ∧
                      root R T ∧
                        (∀ (U : X → X → Prop), root R U → (hit U ↔ ∀ (i j : X), T i j ↔ U i j)) ∧
                          ∀ (C : (X → X → Prop) → Prop),
                            closed C → C R → ∃ U, C U ∧ root R U ∧ ∀ (i j : X), T i j ↔ U i j
```

### `branch_advance`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `t`, 11. `m`, 12. **`w`** (`Joint.rw_marked`), 13. **`two`** (`Profile.IntrinsicSum`), 14. **`hd`** (`Joint.rc_count`), 15. **`prod`** (`Joint.am_mul`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_feedback`, `views_product`, `Joint.ad_right`, `Joint.am_one_left`, `Joint.an_group`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`, `Iff.trans`, `Not`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_minimal` → `branch_advance`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d t m : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rc_count
          Q e o d →
        Joint.am_mul
            Q e o t d m →
          have stage := fun d x T =>
            SameViews
                Q T ∧
              ∃ a,
                (∀ (i : X), T e i ↔ Q a i) ∧
                  Joint.rpow_at
                    Q e o a d x;
          have root := fun R T =>
            SameViews
                Q T ∧
              ∀ (i j : X),
                ReadThrough
                    Q T T i j ↔
                  R i j;
          ∀ (x : X) (R T : X → X → Prop), stage d x R → root R T → stage m x T
```

### `branch_family`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. **`w`** (`Joint.rw_marked`), 13. **`ee`** (`other`), 14. **`two`** (`Profile.IntrinsicSum`), 15. **`power`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_advance`, `branch_count`, `branch_hit`, `branch_real_pair`, `branch_same_scale`, `branch_support`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.rc_count`, `Joint.ro_less`, `Joint.ro_proper`, `Joint.ro_real_square`, `Joint.ro_self`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_one`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_minimal` → `branch_family`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Profile.IntrinsicSum Q e e t →
        Joint.rpow_at
            Q e o t n d →
          have stage := fun d x T =>
            SameViews
                Q T ∧
              ∃ a,
                (∀ (i : X), T e i ↔ Q a i) ∧
                  Joint.rpow_at
                    Q e o a d x;
          have root := fun R T =>
            SameViews
                Q T ∧
              ∀ (i j : X),
                ReadThrough
                    Q T T i j ↔
                  R i j;
          have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
          have hit := fun T => ∃ z, T z z;
          have closed := fun C =>
            ∀ (R : X → X → Prop),
              C R →
                SameViews
                    Q R ∧
                  fixed R ∧ ∃ T, C T ∧ root R T;
          have Dg := fun R =>
            SameViews
                Q R ∧
              hit R;
          ∀ (C : (X → X → Prop) → Prop),
            closed C →
              ∀ (R : X → X → Prop),
                C R →
                  ∀ (x : X),
                    (∀ (i : X), R e i ↔ Q x i) →
                      ∃ T,
                        C T ∧
                          stage d x T ∧
                            Dg T ∧ ∀ (U : X → X → Prop), stage d x U → (hit U ↔ ∀ (i j : X), T i j ↔ U i j)
```

### `branch_minimal`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_advance`, `branch_count`, `branch_family`, `branch_feedback`, `branch_scale`, `branch_support`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.ro_less`, `Joint.rpow_succ`, `Joint.rpow_total`, `Joint.rpow_zero`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Not`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_minimal`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            (∀ (i : X), T e i ↔ Q a i) ∧
              Joint.rpow_at
                Q e o a d x;
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
      have hit := fun T => ∃ z, T z z;
      have closed := fun C =>
        ∀ (R : X → X → Prop),
          C R →
            SameViews
                Q R ∧
              fixed R ∧ ∃ T, C T ∧ root R T;
      have Dg := fun R =>
        SameViews
            Q R ∧
          hit R;
      ∀ (t : X),
        Profile.IntrinsicSum Q e e t →
          ∀ (R : X → X → Prop),
            Dg R →
              ∃ x,
                (∀ (i : X), R e i ↔ Q x i) ∧
                  have reached := fun T =>
                    hit T ∧
                      ∃ n d,
                        Joint.rpow_at
                            Q e o t n d ∧
                          stage d x T;
                  reached R ∧
                    closed reached ∧
                      (∀ (n : X),
                          Joint.rc_count
                              Q e o n →
                            ∃ d T,
                              Joint.rpow_at
                                  Q e o t n d ∧
                                reached T ∧
                                  stage d x T ∧
                                    ∀ (U : X → X → Prop),
                                      stage d x U → (hit U ↔ ∀ (i j : X), T i j ↔ U i j)) ∧
                        ∀ (C : (X → X → Prop) → Prop),
                          closed C →
                            C R → ∀ (T : X → X → Prop), reached T → ∃ U, C U ∧ ∀ (i j : X), T i j ↔ U i j
```

### `branch_positive_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`s`** (`SameViews`), 15. **`hr`** (`Exists`), 16. **`hs`** (`Exists`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_product`, `branch_scale`, `views_product`, `Joint.am_mul`, `Joint.am_total`, `Joint.pmx_map`, `Joint.ro_product`, `Joint.ro_real_square`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff`, `Iff.mp`, `Iff.mpr`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_compatible` → `branch_positive_product`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q S →
          (∃ i, R i i) →
            (∃ j, S j j) →
              SameViews
                  Q
                  (ReadThrough
                    Q R S) ∧
                ∃ z,
                  ReadThrough
                    Q R S z z
```

### `branch_product_square`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. `A`, 12. `B`, 13. **`w`** (`Joint.rw_marked`), 14. **`ee`** (`other`), 15. **`r`** (`SameViews`), 16. **`s`** (`SameViews`), 17. **`a`** (`SameViews`), 18. **`b`** (`SameViews`), 19. **`aa`** (`forall`), 20. **`bb`** (`forall`), 21. `i`, 22. `j`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_product`, `branch_root_scale`, `branch_scale`, `views_product`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_total`, `Joint.pmx_map`, `Joint.rr_square_product`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compatible` → `branch_product_square`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f : X} {A B : X → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q S →
          SameViews
              Q A →
            SameViews
                Q B →
              (∀ (i j : X),
                  ReadThrough
                      Q A A i j ↔
                    R i j) →
                (∀ (i j : X),
                    ReadThrough
                        Q B B i j ↔
                      S i j) →
                  ∀ (i j : X),
                    ReadThrough
                        Q
                        (ReadThrough
                          Q A B)
                        (ReadThrough
                          Q A B)
                        i j ↔
                      ReadThrough
                        Q R S i j
```

### `branch_compatible`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_continue`, `branch_positive_product`, `branch_product_square`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compatible`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have hit := fun T => ∃ z, T z z;
      have Dg := fun R =>
        SameViews
            Q R ∧
          hit R;
      ∀ (R S : X → X → Prop),
        Dg R →
          Dg S →
            Dg
                (ReadThrough
                  Q R S) ∧
              ∀ (A B : X → X → Prop),
                root R A →
                  root S B →
                    hit A →
                      hit B →
                        Dg
                            (ReadThrough
                              Q A B) ∧
                          root
                              (ReadThrough
                                Q R S)
                              (ReadThrough
                                Q A B) ∧
                            ∀ (U : X → X → Prop),
                              root
                                  (ReadThrough
                                    Q R S)
                                  U →
                                (hit U ↔
                                  ∀ (i j : X),
                                    ReadThrough
                                        Q A B i j ↔
                                      U i j)
```

### `branch_reverse_root`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `T`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`sym`** (`forall`), 15. **`s`** (`SameViews`), 16. **`root`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `OrbitPlane.Aligned`, `branch_root_scale`, `branch_scale`, `branch_symmetric`, `branch_transpose`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_star`, `Joint.am_star_total`, `Joint.rr_square_star`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_separation` → `branch_reverse_root`

```lean
∀ {X : Type} {Q M D P R T : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (i j : X), R i j ↔ R j i) →
          SameViews
              Q T →
            (∀ (i j : X),
                ReadThrough
                    Q T T i j ↔
                  R i j) →
              have U := fun i j => T j i;
              SameViews
                  Q U ∧
                ∀ (i j : X),
                  ReadThrough
                      Q U U i j ↔
                    R i j
```

### `branch_separation`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_continue`, `branch_next_symmetry`, `branch_reverse_root`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_separation`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
      have hit := fun T => ∃ z, T z z;
      have separates := fun R =>
        ∃ A,
          (∀ (T U : X → X → Prop), (∀ (i j : X), T i j ↔ U j i) → (A T ↔ A U)) ∧
            ∃ T, root R T ∧ A T ∧ ∀ (U : X → X → Prop), root R U → A U → ∀ (i j : X), T i j ↔ U i j;
      ∀ (R : X → X → Prop),
        SameViews
            Q R →
          fixed R →
            (separates R ↔ hit R) ∧
              ∀ (T : X → X → Prop), root R T → (root R fun i j => T j i) ∧ (fixed T ↔ hit R)
```

### `branch_turn_graph`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `T`, 7. `K`, 8. `L`, 9. `e`, 10. `o`, 11. `f`, 12. `n`, 13. **`w`** (`Joint.rw_marked`), 14. **`ee`** (`other`), 15. **`sol`** (`Joint.rax_solution`), 16. **`k`** (`forall`), 17. **`l`** (`forall`), 18. **`en`** (`Profile.IntrinsicSum`), 19. **`r`** (`SameViews`), 20. **`unit`** (`forall`), 21. **`s`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_root_scale`, `branch_scale`, `Joint.ad_axis`, `Joint.am_congr`, `Joint.am_move`, `Joint.am_mul`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.hs_selected_both`, `Joint.hs_selected_iff`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.rax_solution`, `Joint.rw_marked`, `State.Links`, `Profile.TableSelected`, `Iff`
- **Shortest path**  `complexity_return` → `branch_turn` → `branch_turn_graph`

```lean
∀ {X : Type} {Q M D P T : X → X → Prop} {K L : X → X → X → Prop} {e o f n : X},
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
            Profile.IntrinsicSum Q e n o →
              SameViews
                  Q
                  (State.Links
                    K) →
                (∀ (i : X),
                    State.Links
                        K e i ↔
                      Q n i) →
                  SameViews
                      Q T →
                    have H := fun x y => ∀ (i : X), T x i ↔ Q y i;
                    have equation :=
                      ∀ (i j : X),
                        ReadThrough
                            Q T T i j ↔
                          State.Links
                            K i j;
                    (equation ↔ Profile.TableSelected K H) ∧
                      (equation ↔ Profile.TableSelected L H)
```

### `branch_turn`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`sol`** (`Joint.rax_solution`), 14. **`k`** (`forall`), 15. **`l`** (`forall`), 16. **`back`** (`forall`), 17. **`row`** (`forall`), 18. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_compact`, `branch_hit`, `branch_identify`, `branch_lift`, `branch_root_scale`, `branch_same_scale`, `branch_scale`, `branch_separation`, `branch_symmetric`, `branch_transpose`, `branch_turn_graph`, `views_congr`, `views_self`, `Joint.ad_axis`, `Joint.ag_laws.inverse`, `Joint.am_mul`, `Joint.am_one_live`, `Joint.am_star`, `Joint.am_star_total`, `Joint.an_group`, `Joint.an_self`, `Joint.an_skew`, `Joint.an_unique`, `Joint.pmx_map`, `Joint.ro_proper`, `Joint.ro_real_square`, `Joint.ro_unit`, `Joint.rr_square_split`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.rax_solution`, `Joint.rw_marked`, `State.Links`, `Profile.TableSelected`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_turn`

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
            (∀ (i j : X),
                Q i j ↔
                  State.Links
                    L i j) →
              (∀ (t u : X),
                  Profile.IntrinsicSum Q t u o ↔
                    ∀ (x : X),
                      State.Links
                          K t x ↔
                        Q u x) →
                (∀ (x : X),
                    Contact.A Q e x →
                      ∃ T,
                        (SameViews
                              Q T ∨
                            ∀ (i j : X), ¬T i j) ∧
                          ∀ (S : X → X → Prop),
                            SameViews
                                Q S →
                              ∀ (i : X),
                                Contact.A Q e i →
                                  (S x i ↔
                                    ReadThrough
                                      Q T
                                      (ReadThrough
                                        Q S T)
                                      e i)) →
                  have root := fun R T =>
                    SameViews
                        Q T ∧
                      ∀ (i j : X),
                        ReadThrough
                            Q T T i j ↔
                          R i j;
                  have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
                  have hit := fun T => ∃ z, T z z;
                  have separates := fun R =>
                    ∃ A,
                      (∀ (T U : X → X → Prop), (∀ (i j : X), T i j ↔ U j i) → (A T ↔ A U)) ∧
                        ∃ T,
                          root R T ∧ A T ∧ ∀ (U : X → X → Prop), root R U → A U → ∀ (i j : X), T i j ↔ U i j;
                  fixed
                      (State.Links
                        L) ∧
                    hit
                        (State.Links
                          L) ∧
                      separates
                          (State.Links
                            L) ∧
                        fixed
                            (State.Links
                              K) ∧
                          ¬hit
                                (State.Links
                                  K) ∧
                            ¬separates
                                  (State.Links
                                    K) ∧
                              (∃ T,
                                  root
                                    (State.Links
                                      K)
                                    T) ∧
                                (∀ (T : X → X → Prop),
                                    SameViews
                                        Q T →
                                      have H := fun x y => ∀ (i : X), T x i ↔ Q y i;
                                      (root
                                            (State.Links
                                              K)
                                            T ↔
                                          Profile.TableSelected K
                                            H) ∧
                                        (root
                                            (State.Links
                                              K)
                                            T ↔
                                          Profile.TableSelected L
                                            H)) ∧
                                  ∀ (T : X → X → Prop),
                                    root
                                        (State.Links
                                          K)
                                        T →
                                      (root
                                          (State.Links
                                            K)
                                          fun i j => T j i) ∧
                                        (∃ i, T e i ∧ ¬T i e) ∧
                                          ∀ (U : X → X → Prop),
                                            root
                                                (State.Links
                                                  K)
                                                U →
                                              (∀ (i j : X), T i j ↔ U i j) ∨ ∀ (i j : X), T j i ↔ U i j
```

### `branch_positive_eq`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `x`, 12. `y`, 13. **`w`** (`Joint.rw_marked`), 14. **`ha`** (`Joint.ro_positive`), 15. **`hb`** (`Joint.ro_positive`), 16. **`aa`** (`Joint.am_mul`), 17. **`bb`** (`Joint.am_mul`), 18. **`xy`** (`LocalBook.SameRow`)
- **Proof dependencies beyond the statement**  `And.left`, `And.right`, `Profile.IntrinsicSum`, `Joint.am_move`, `Joint.am_refl`, `Joint.ro_proper`, `Joint.ro_real_square`, `Joint.rr_square_split`, `False.elim`, `Not`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Joint.am_mul`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`
- **Shortest path**  `complexity_return` → `branch_calibration` → `branch_positive_eq`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b x y : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ro_positive
        Q e o a →
      Joint.ro_positive
          Q e o b →
        Joint.am_mul
            Q e o a a x →
          Joint.am_mul
              Q e o b b y →
            LocalBook.SameRow Q x y →
              LocalBook.SameRow Q a b
```

### `branch_positive_root`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. **`w`** (`Joint.rw_marked`), 11. **`hx`** (`Joint.ro_positive`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_real_root`, `Joint.am_zero`, `Joint.ro_real_square`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`, `Not`, `Or`, `Or.inl`
- **Statement dependencies**  `And`, `Joint.am_mul`, `Joint.ro_positive`, `Joint.rw_marked`, `Exists`
- **Shortest path**  `complexity_return` → `branch_build` → `branch_normalize` → `branch_positive_root`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ro_positive
        Q e o x →
      ∃ a,
        Joint.ro_positive
            Q e o a ∧
          Joint.am_mul
            Q e o a a x
```

### `branch_axis_pair`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `b`, 10. `u`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`xu`** (`Joint.am_star`), 14. **`xx`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `OrbitPlane.Aligned`, `Joint.am_closed`, `Joint.am_move`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_star_rev`, `Joint.am_total`, `Joint.am_unit`, `Joint.ap_scalar`, `Joint.ap_unique`, `Joint.aq_norm`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`
- **Statement dependencies**  `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_diagonal_product` → `branch_axis_pair`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f b u x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.am_star
        Q e o x u →
      Joint.ap_value
          Q e o x x b →
        Joint.am_mul
          Q e o x u b
```

### `branch_balance`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `b`, 10. `x`, 11. `y`, 12. `z`, 13. `r`, 14. `p`, 15. **`w`** (`Joint.rw_marked`), 16. **`ax`** (`OrbitPlane.Aligned`), 17. **`xx`** (`Joint.ap_value`), 18. **`hr`** (`Joint.ro_positive`), 19. **`rr`** (`Joint.am_mul`), 20. **`xr`** (`Profile.IntrinsicSum`), 21. **`yz`** (`Joint.am_star`), 22. **`tr`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_axis_pair`, `Joint.ad_axis`, `Joint.ad_right`, `Joint.ag_distrib`, `Joint.ag_laws`, `Joint.ag_laws.comm`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_is_zero`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_axis`, `Joint.am_star_congr`, `Joint.am_star_rev`, `Joint.am_star_total`, `Joint.am_total`, `Joint.am_zero`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.ap_compat`, `Joint.ap_star_add`, `Joint.ap_total`, `Joint.aq_comm`, `Joint.aq_null`, `Joint.ro_diag`, `Joint.ro_quot`, `Joint.ro_real_square`, `Joint.ro_self`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.inl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`
- **Shortest path**  `complexity_return` → `branch_calibration` → `branch_balance`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f b x y z r p : X},
  Joint.rw_marked
      Q e o f M D P →
    OrbitPlane.Aligned Q e x →
      Joint.ap_value
          Q e o x x b →
        Joint.ro_positive
            Q e o r →
          Joint.am_mul
              Q e o r r b →
            Profile.IntrinsicSum Q x r y →
              Joint.am_star
                  Q e o y z →
                Profile.IntrinsicSum Q y z p →
                  (∃ q,
                      Joint.am_mul
                          Q e o y y q ∧
                        Joint.am_mul
                          Q e o x p q) ∧
                    (∃ c,
                        Joint.ap_value
                            Q e o y y c ∧
                          Joint.am_mul
                            Q e o p r c) ∧
                      (¬LocalBook.SameRow Q y o →
                        Joint.ro_positive
                          Q e o p)
```

### `branch_regular`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `b`, 10. `x`, 11. `y`, 12. `r`, 13. **`w`** (`Joint.rw_marked`), 14. **`live`** (`Not`), 15. **`xx`** (`Joint.ap_value`), 16. **`hr`** (`Joint.ro_positive`), 17. **`rr`** (`Joint.am_mul`), 18. **`xr`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_axis_pair`, `branch_positive_eq`, `branch_real_neg`, `Joint.ag_laws.comm`, `Joint.ag_laws.inverse`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.an_axis`, `Joint.an_group`, `Joint.an_left`, `Joint.aq_live`, `Joint.ro_proper`, `Joint.ro_self`, `Joint.rr_sign`, `Joint.rr_square_product`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists`, `Exists.casesOn`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.casesOn`
- **Statement dependencies**  `Profile.IntrinsicSum`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_calibration` → `branch_regular`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f b x y r : X},
  Joint.rw_marked
      Q e o f M D P →
    ¬LocalBook.SameRow Q x o →
      Joint.ap_value
          Q e o x x b →
        Joint.ro_positive
            Q e o r →
          Joint.am_mul
              Q e o r r b →
            Profile.IntrinsicSum Q x r y →
              (¬LocalBook.SameRow Q y o ↔
                Joint.am_star
                    Q e o x x →
                  Joint.ro_real_square
                    Q e o x)
```

### `branch_normalize`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `x`, 10. `i`, 11. **`w`** (`Joint.rw_marked`), 12. **`ax`** (`OrbitPlane.Aligned`), 13. **`live`** (`Not`), 14. **`ai`** (`OrbitPlane.Aligned`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `branch_balance`, `branch_positive_root`, `Joint.ad_axis`, `Joint.ag_laws.reversible`, `Joint.am_is_zero`, `Joint.am_refl`, `Joint.am_star_total`, `Joint.am_total`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.ap_compat`, `Joint.ap_divide`, `Joint.ap_total`, `Joint.aq_null`, `Joint.ro_cases`, `Joint.ro_diag`, `Joint.ro_real_square`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_build` → `branch_normalize`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f x i : X},
  Joint.rw_marked
      Q e o f M D P →
    OrbitPlane.Aligned Q e x →
      ¬LocalBook.SameRow Q x o →
        OrbitPlane.Aligned Q e i →
          ∃ a b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y)
```

### `branch_normalized_square`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `n`, 11. `x`, 12. `i`, 13. **`w`** (`Joint.rw_marked`), 14. **`en`** (`Profile.IntrinsicSum`), 15. **`ii`** (`Joint.am_mul`), 16. **`ax`** (`OrbitPlane.Aligned`), 17. **`live`** (`Not`), 18. **`out`** (`Exists`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_balance`, `branch_regular`, `Joint.ad_axis`, `Joint.ag_laws.comm`, `Joint.ag_laws.reversible`, `Joint.ag_rows`, `Joint.am_cancel`, `Joint.am_closed`, `Joint.am_congr`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_total`, `Joint.am_trans`, `Joint.an_group`, `Joint.an_left`, `Joint.aq_comm`, `Joint.ro_add`, `Joint.ro_quot`, `Joint.ro_self`, `Joint.rr_square_product`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_build` → `branch_normalized_square`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a n x i : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e n o →
      Joint.am_mul
          Q e o i i n →
        OrbitPlane.Aligned Q e x →
          ¬LocalBook.SameRow Q x o →
            (∃ b r y,
                Joint.ap_value
                    Q e o x x b ∧
                  Joint.ro_positive
                      Q e o r ∧
                    Joint.am_mul
                        Q e o r r b ∧
                      Profile.IntrinsicSum Q x r y ∧
                        ((LocalBook.SameRow Q y o ∧
                            ∃ s,
                              Joint.ro_positive
                                  Q e o s ∧
                                Joint.am_mul
                                    Q e o s s r ∧
                                  Joint.am_mul
                                    Q e o i s a) ∨
                          ¬LocalBook.SameRow Q y o ∧
                            ∃ z p d,
                              Joint.am_star
                                  Q e o y z ∧
                                Profile.IntrinsicSum Q y z p ∧
                                  Joint.ro_positive
                                      Q e o d ∧
                                    Joint.am_mul
                                        Q e o d d p ∧
                                      Joint.am_mul
                                        Q e o a d y)) →
              Joint.am_mul
                  Q e o a a x ∧
                (Joint.am_star
                    Q e o a a →
                  Joint.ro_real_square
                    Q e o a)
```

### `branch_direction`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `x`, 11. `i`, 12. `i'`, 13. `x'`, 14. `a'`, 15. **`w`** (`Joint.rw_marked`), 16. **`live`** (`Not`), 17. **`eq`** (`LocalBook.SameRow`), 18. **`left`** (`Exists`), 19. **`right`** (`Exists`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.right`, `branch_positive_eq`, `branch_regular`, `Joint.ad_axis`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_cancel`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_congr`, `Joint.am_trans`, `Joint.an_group`, `Joint.ap_compat`, `Joint.ap_unique`, `Joint.aq_comm`, `Exists.casesOn`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_agree` → `branch_direction`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a x i i' x' a' : X},
  Joint.rw_marked
      Q e o f M D P →
    ¬LocalBook.SameRow Q x o →
      LocalBook.SameRow Q x x' →
        (∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y)) →
          (∃ b r y,
              Joint.ap_value
                  Q e o x' x' b ∧
                Joint.ro_positive
                    Q e o r ∧
                  Joint.am_mul
                      Q e o r r b ∧
                    Profile.IntrinsicSum Q x' r y ∧
                      ((LocalBook.SameRow Q y o ∧
                          ∃ s,
                            Joint.ro_positive
                                Q e o s ∧
                              Joint.am_mul
                                  Q e o s s r ∧
                                Joint.am_mul
                                  Q e o i' s a') ∨
                        ¬LocalBook.SameRow Q y o ∧
                          ∃ z p d,
                            Joint.am_star
                                Q e o y z ∧
                              Profile.IntrinsicSum Q y z p ∧
                                Joint.ro_positive
                                    Q e o d ∧
                                  Joint.am_mul
                                      Q e o d d p ∧
                                    Joint.am_mul
                                      Q e o a' d y)) →
            (LocalBook.SameRow Q a a' ↔
              LocalBook.SameRow Q i i' ∨
                (Joint.am_star
                    Q e o x x →
                  Joint.ro_real_square
                    Q e o x))
```

### `branch_turn_normal`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `n`, 10. `i`, 11. **`w`** (`Joint.rw_marked`), 12. **`en`** (`Profile.IntrinsicSum`), 13. **`ai`** (`OrbitPlane.Aligned`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `Joint.ag_laws.comm`, `Joint.ag_laws.reversible`, `Joint.ag_rows`, `Joint.am_one_left`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_unit`, `Joint.an_axis`, `Joint.an_group`, `Joint.an_left`, `Joint.an_self`, `Joint.ap_scalar`, `Joint.aq_norm`, `Joint.ro_unit`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Or.inl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_reproduce` → `branch_turn_normal`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f n i : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e n o →
      OrbitPlane.Aligned Q e i →
        ∃ b r y,
          Joint.ap_value
              Q e o n n b ∧
            Joint.ro_positive
                Q e o r ∧
              Joint.am_mul
                  Q e o r r b ∧
                Profile.IntrinsicSum Q n r y ∧
                  ((LocalBook.SameRow Q y o ∧
                      ∃ s,
                        Joint.ro_positive
                            Q e o s ∧
                          Joint.am_mul
                              Q e o s s r ∧
                            Joint.am_mul
                              Q e o i s i) ∨
                    ¬LocalBook.SameRow Q y o ∧
                      ∃ z p d,
                        Joint.am_star
                            Q e o y z ∧
                          Profile.IntrinsicSum Q y z p ∧
                            Joint.ro_positive
                                Q e o d ∧
                              Joint.am_mul
                                  Q e o d d p ∧
                                Joint.am_mul
                                  Q e o i d y)
```

### `branch_build`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_direction`, `branch_hit`, `branch_normalize`, `branch_normalized_square`, `branch_root_scale`, `branch_scale`, `branch_symmetric`, `repeat_paired`, `views_congr`, `views_product`, `views_table`, `Joint.ad_axis`, `Joint.ag_laws.inverse`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_total`, `Joint.am_zero`, `Joint.an_group`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.ro_real_square`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_build`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        have good := fun U => fixed U → hit U;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
        ∀ (I : X → X → Prop),
          root
              (State.Links
                K)
              I →
            ∀ (R : X → X → Prop),
              SameViews
                  Q R →
                root R (build I R) ∧
                  good (build I R) ∧
                    (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
                      ∀ (i x a : X), row I i → row R x → compute i x a → row (build I R) a
```

### `branch_agree`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_build`, `branch_direction`, `branch_hit`, `branch_same_scale`, `branch_symmetric`, `Joint.ro_real_square`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_agree`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        have good := fun U => fixed U → hit U;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
        ∀ (I J : X → X → Prop),
          root
              (State.Links
                K)
              I →
            root
                (State.Links
                  K)
                J →
              ∀ (R S : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q S →
                    (∀ (u v : X), R u v ↔ S u v) →
                      ((∀ (u v : X), build I R u v ↔ build J S u v) ↔ (∀ (u v : X), I u v ↔ J u v) ∨ good R)
```

### `branch_direct`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_regular`, `branch_scale`, `branch_symmetric`, `Joint.am_refl`, `Joint.am_zero`, `Joint.ra_origin`, `Joint.ro_real_square`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_consensus` → `branch_direct`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
      have hit := fun T => ∃ z, T z z;
      have good := fun U => fixed U → hit U;
      have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
      have compute := fun i x a =>
        ∃ b r y,
          Joint.ap_value
              Q e o x x b ∧
            Joint.ro_positive
                Q e o r ∧
              Joint.am_mul
                  Q e o r r b ∧
                Profile.IntrinsicSum Q x r y ∧
                  ((LocalBook.SameRow Q y o ∧
                      ∃ s,
                        Joint.ro_positive
                            Q e o s ∧
                          Joint.am_mul
                              Q e o s s r ∧
                            Joint.am_mul
                              Q e o i s a) ∨
                    ¬LocalBook.SameRow Q y o ∧
                      ∃ z p d,
                        Joint.am_star
                            Q e o y z ∧
                          Profile.IntrinsicSum Q y z p ∧
                            Joint.ro_positive
                                Q e o d ∧
                              Joint.am_mul
                                  Q e o d d p ∧
                                Joint.am_mul
                                  Q e o a d y);
      have run := fun i R u v =>
        ∃ x a z,
          row R x ∧
            compute i x a ∧
              Joint.am_mul
                  Q e o a u z ∧
                Q z v;
      have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
      have next := run o;
      ∀ (I : X → X → Prop),
        SameViews
            Q I →
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∀ (u v : X), next R u v ↔ good R ∧ build I R u v
```

### `branch_reproduce`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_build`, `branch_same_scale`, `branch_scale`, `branch_turn_normal`, `views_congr`, `views_product`, `Joint.ag_laws.inverse`, `Joint.am_refl`, `Joint.an_group`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_reproduce`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
        ∀ (I : X → X → Prop),
          root
              (State.Links
                K)
              I →
            ∀ (u v : X),
              build I
                  (State.Links
                    K)
                  u v ↔
                I u v
```

### `branch_parent`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `branch_root_scale`, `branch_same_scale`, `branch_scale`, `Joint.am_congr`, `Joint.am_mul`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_successor` → `branch_parent`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      ∀ (R S A B : X → X → Prop),
        SameViews
            Q R →
          SameViews
              Q S →
            root R A → root S B → (∀ (u v : X), A u v ↔ B u v) → ∀ (u v : X), R u v ↔ S u v
```

### `branch_successor`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_agree`, `branch_build`, `branch_direct`, `branch_parent`, `branch_root_scale`, `branch_scale`, `views_congr`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_successor`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        have good := fun U => fixed U → hit U;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have next := run o;
        have safe := fun R =>
          SameViews
              Q R ∧
            good R;
        (∃ I,
            root
              (State.Links
                K)
              I) →
          (∀ (R : X → X → Prop), safe R → root R (next R) ∧ good (next R)) ∧
            ∀ (R S : X → X → Prop),
              safe R → safe S → ((∀ (u v : X), next R u v ↔ next S u v) ↔ ∀ (u v : X), R u v ↔ S u v)
```

### `branch_iterate`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. `d`, 11. `n`, 12. `t`, 13. **`w`** (`Joint.rw_marked`), 14. **`ee`** (`other`), 15. **`face`** (`forall`), 16. **`two`** (`Profile.IntrinsicSum`), 17. **`power`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `OrbitPlane.Aligned`, `branch_action`, `branch_add`, `branch_advance`, `branch_count_row`, `branch_successor`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.rpow_count`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_one`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.rfl`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_route` → `branch_iterate`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        Profile.IntrinsicSum Q e e t →
          Joint.rpow_at
              Q e o t n d →
            have root := fun R T =>
              SameViews
                  Q T ∧
                ∀ (i j : X),
                  ReadThrough
                      Q T T i j ↔
                    R i j;
            have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
            have hit := fun T => ∃ z, T z z;
            have good := fun U => fixed U → hit U;
            have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
            have compute := fun i x a =>
              ∃ b r y,
                Joint.ap_value
                    Q e o x x b ∧
                  Joint.ro_positive
                      Q e o r ∧
                    Joint.am_mul
                        Q e o r r b ∧
                      Profile.IntrinsicSum Q x r y ∧
                        ((LocalBook.SameRow Q y o ∧
                            ∃ s,
                              Joint.ro_positive
                                  Q e o s ∧
                                Joint.am_mul
                                    Q e o s s r ∧
                                  Joint.am_mul
                                    Q e o i s a) ∨
                          ¬LocalBook.SameRow Q y o ∧
                            ∃ z p d,
                              Joint.am_star
                                  Q e o y z ∧
                                Profile.IntrinsicSum Q y z p ∧
                                  Joint.ro_positive
                                      Q e o d ∧
                                    Joint.am_mul
                                        Q e o d d p ∧
                                      Joint.am_mul
                                        Q e o a d y);
            have run := fun i R u v =>
              ∃ x a z,
                row R x ∧
                  compute i x a ∧
                    Joint.am_mul
                        Q e o a u z ∧
                      Q z v;
            have next := run o;
            have safe := fun R =>
              SameViews
                  Q R ∧
                good R;
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  row T a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have trace := fun F n =>
              ∀ (R : X → X → Prop) (C : X → (X → X → Prop) → Prop),
                (∀ (j : X), LocalBook.SameRow Q j o → C j R) →
                  (∀ (j k : X) (U : X → X → Prop),
                      Joint.rc_count
                          Q e o j →
                        Profile.IntrinsicSum Q j e k →
                          C j U → C k (next U)) →
                    C n (F R);
            (∃ I,
                root
                  (State.Links
                    K)
                  I) →
              Joint.rc_count
                  Q e o d ∧
                ∃ F,
                  trace F n ∧
                    (∀ (R : X → X → Prop), safe R → safe (F R) ∧ ∀ (x : X), row R x → stage d x (F R)) ∧
                      ∀ (R S : X → X → Prop),
                        safe R → safe S → ((∀ (u v : X), F R u v ↔ F S u v) ↔ ∀ (u v : X), R u v ↔ S u v)
```

### `branch_route`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_agree`, `branch_build`, `branch_iterate`, `branch_root_scale`, `branch_scale`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_one_left`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rpow_add`, `Joint.rpow_succ`, `Joint.rpow_total`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_route`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        have good := fun U => fixed U → hit U;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
        have next := run o;
        have safe := fun R =>
          SameViews
              Q R ∧
            good R;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              row T a ∧
                Joint.rpow_at
                  Q e o a d x;
        have trace := fun F n =>
          ∀ (R : X → X → Prop) (C : X → (X → X → Prop) → Prop),
            (∀ (j : X), LocalBook.SameRow Q j o → C j R) →
              (∀ (j k : X) (U : X → X → Prop),
                  Joint.rc_count
                      Q e o j →
                    Profile.IntrinsicSum Q j e k →
                      C j U → C k (next U)) →
                C n (F R);
        (∃ I,
            root
              (State.Links
                K)
              I) →
          ∀ (t : X),
            Profile.IntrinsicSum Q e e t →
              ∀ (n : X),
                Joint.rc_count
                    Q e o n →
                  ∃ j m,
                    Profile.IntrinsicSum Q n e j ∧
                      Joint.rpow_at
                          Q e o t j m ∧
                        ∃ F,
                          trace F n ∧
                            (∀ (I : X → X → Prop),
                                root
                                    (State.Links
                                      K)
                                    I →
                                  ∀ (R : X → X → Prop),
                                    SameViews
                                        Q R →
                                      safe (F (build I R)) ∧ ∀ (x : X), row R x → stage m x (F (build I R))) ∧
                              ∀ (I J : X → X → Prop),
                                root
                                    (State.Links
                                      K)
                                    I →
                                  root
                                      (State.Links
                                        K)
                                      J →
                                    ∀ (R S : X → X → Prop),
                                      SameViews
                                          Q R →
                                        SameViews
                                            Q S →
                                          (∀ (u v : X), R u v ↔ S u v) →
                                            ((∀ (u v : X), F (build I R) u v ↔ F (build J S) u v) ↔
                                              (∀ (u v : X), I u v ↔ J u v) ∨ good R)
```

### `branch_interface`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_root_scale`, `repeat_paired`, `views_table`, `Joint.am_star`, `Joint.am_star_axis`, `Joint.aq_live`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.ro_real_square`, `Joint.ro_self`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or.resolve_left`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.ro_positive`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_interface`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have hit := fun T => ∃ z, T z z;
      have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
      (∀ (x : X),
          Joint.ro_positive
              Q e o x ↔
            ∃ R,
              SameViews
                  Q R ∧
                hit R ∧ row R x) ∧
        ∀ (x a : X),
          Joint.ro_positive
                Q e o a ∧
              Joint.am_mul
                Q e o a a x ↔
            ∃ R T,
              SameViews
                  Q R ∧
                hit R ∧ row R x ∧ root R T ∧ hit T ∧ row T a
```

### `branch_calibration`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_balance`, `branch_diag_square`, `branch_hit`, `branch_positive_eq`, `branch_regular`, `branch_root_scale`, `branch_symmetric`, `Joint.am_is_zero`, `Joint.am_refl`, `Joint.am_zero`, `Joint.ap_compat`, `Joint.ap_total`, `Joint.aq_null`, `Joint.ro_diag`, `Joint.ro_real_square`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or`, `Or.inl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_calibration`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have root := fun R T =>
        SameViews
            Q T ∧
          ∀ (i j : X),
            ReadThrough
                Q T T i j ↔
              R i j;
      have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
      have hit := fun T => ∃ z, T z z;
      have good := fun U => fixed U → hit U;
      have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
      ∀ (R T : X → X → Prop),
        SameViews
            Q R →
          root R T →
            ∀ (x a : X),
              row R x →
                row T a →
                  ∀ (b r y : X),
                    Joint.ap_value
                        Q e o x x b →
                      Joint.ro_positive
                          Q e o r →
                        Joint.am_mul
                            Q e o r r b →
                          Profile.IntrinsicSum Q x r y →
                            Joint.ap_value
                                Q e o a a r ∧
                              (¬LocalBook.SameRow Q y o ↔ good R) ∧
                                ∀ (z p : X),
                                  Joint.am_star
                                      Q e o y z →
                                    Profile.IntrinsicSum Q y z p →
                                      (∃ q,
                                          Joint.am_mul
                                              Q e o y y q ∧
                                            Joint.am_mul
                                              Q e o x p q) ∧
                                        (∃ c,
                                            Joint.ap_value
                                                Q e o y y c ∧
                                              Joint.am_mul
                                                Q e o p r c) ∧
                                          (¬LocalBook.SameRow Q y o →
                                            Joint.ro_positive
                                              Q e o p)
```

### `branch_consensus`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_agree`, `branch_build`, `branch_direct`, `branch_identify`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.am_mul`, `Joint.am_star`, `Joint.ap_value`, `Joint.ro_positive`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_consensus`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have root := fun R T =>
          SameViews
              Q T ∧
            ∀ (i j : X),
              ReadThrough
                  Q T T i j ↔
                R i j;
        have fixed := fun T => ∀ (i j : X), T i j ↔ T j i;
        have hit := fun T => ∃ z, T z z;
        have good := fun U => fixed U → hit U;
        have row := fun U a => ∀ (j : X), U e j ↔ Q a j;
        have compute := fun i x a =>
          ∃ b r y,
            Joint.ap_value
                Q e o x x b ∧
              Joint.ro_positive
                  Q e o r ∧
                Joint.am_mul
                    Q e o r r b ∧
                  Profile.IntrinsicSum Q x r y ∧
                    ((LocalBook.SameRow Q y o ∧
                        ∃ s,
                          Joint.ro_positive
                              Q e o s ∧
                            Joint.am_mul
                                Q e o s s r ∧
                              Joint.am_mul
                                Q e o i s a) ∨
                      ¬LocalBook.SameRow Q y o ∧
                        ∃ z p d,
                          Joint.am_star
                              Q e o y z ∧
                            Profile.IntrinsicSum Q y z p ∧
                              Joint.ro_positive
                                  Q e o d ∧
                                Joint.am_mul
                                    Q e o d d p ∧
                                  Joint.am_mul
                                    Q e o a d y);
        have run := fun i R u v =>
          ∃ x a z,
            row R x ∧
              compute i x a ∧
                Joint.am_mul
                    Q e o a u z ∧
                  Q z v;
        have build := fun I R u v => ∃ i, row I i ∧ run i R u v;
        have next := run o;
        (∃ I,
            root
              (State.Links
                K)
              I) →
          (∀ (I : X → X → Prop),
              root
                  (State.Links
                    K)
                  I →
                (root
                    (State.Links
                      K)
                    fun i j => I j i) ∧
                  (∃ i, I e i ∧ ¬I i e) ∧
                    ∀ (U : X → X → Prop),
                      root
                          (State.Links
                            K)
                          U →
                        (∀ (i j : X), I i j ↔ U i j) ∨ ∀ (i j : X), I j i ↔ U i j) →
            ∀ (R : X → X → Prop),
              SameViews
                  Q R →
                (∀ (u v : X),
                    next R u v ↔
                      ∀ (I : X → X → Prop),
                        root
                            (State.Links
                              K)
                            I →
                          build I R u v) ∧
                  (good R ↔ ∃ i, next R e i) ∧ (¬good R → ∀ (u v : X), ¬next R u v)
```

### `branch_pair_move`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `u`, 12. `v`, 13. `x`, 14. `y`, 15. `p`, 16. `q`, 17. **`w`** (`Joint.rw_marked`), 18. **`aa`** (`Joint.ap_value`), 19. **`ax`** (`Joint.am_mul`), 20. **`ay`** (`Joint.am_mul`), 21. **`xy`** (`Joint.ap_value`), 22. **`uv`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `OrbitPlane.Aligned`, `branch_axis_pair`, `Joint.ad_axis`, `Joint.ah_right`, `Joint.am_closed`, `Joint.am_compose`, `Joint.am_move`, `Joint.am_refl`, `Joint.am_star`, `Joint.am_star_total`, `Joint.am_total`, `Joint.ap_linear`, `Joint.ap_unique`, `Joint.aq_comm`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff`
- **Statement dependencies**  `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_transport` → `branch_pair_move`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b u v x y p q : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ap_value
        Q e o a a b →
      Joint.am_mul
          Q e o a x u →
        Joint.am_mul
            Q e o a y v →
          Joint.ap_value
              Q e o x y p →
            Joint.ap_value
                Q e o u v q →
              Joint.am_mul
                Q e o b p q
```

### `branch_diag_row`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `e`, 8. `o`, 9. `f`, 10. `x`, 11. `p`, 12. **`w`** (`Joint.rw_marked`), 13. **`ee`** (`other`), 14. **`r`** (`SameViews`), 15. **`ex`** (`forall`), 16. **`xx`** (`Joint.ap_value`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_axis_pair`, `branch_hit`, `branch_product`, `branch_transpose`, `views_product`, `Joint.am_mul`, `Joint.am_star`, `Joint.am_star_total`, `Joint.aq_comm`, `Joint.pmx_map`, `Joint.ro_diag`, `Joint.ro_real_square`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff.mpr`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_diagonal_product` → `branch_diag_row`

```lean
∀ {X : Type} {Q M D P R : X → X → Prop} {e o f x p : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        (∀ (i : X), R e i ↔ Q x i) →
          Joint.ap_value
              Q e o x x p →
            have B :=
              ReadThrough
                Q R fun i j => R j i;
            SameViews
                Q B ∧
              (∃ z, B z z) ∧ ∀ (i : X), B e i ↔ Q p i
```

### `branch_transport`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_axis_pair`, `branch_diag_row`, `branch_pair_move`, `branch_product`, `branch_same_scale`, `branch_scale`, `branch_transpose`, `views_product`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_star`, `Joint.am_star_total`, `Joint.am_unit`, `Joint.ap_compat`, `Joint.ap_scalar`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_transport`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have flip := fun A i j => A j i;
      have diag := fun A =>
        ReadThrough
          Q A (flip A);
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have carries := fun A B =>
        ∀ (x y u v p q : X),
          move A x u →
            move A y v →
              Joint.ap_value
                  Q e o x y p →
                Joint.ap_value
                    Q e o u v q →
                  move B p q;
      ∀ (R : X → X → Prop),
        SameViews
            Q R →
          pos (diag R) ∧
            SameViews
                Q (flip R) ∧
              equal (diag R) (diag (flip R)) ∧
                (∀ (x : X),
                    move R e x →
                      ∀ (p : X),
                        move (diag R) e p ↔
                          Joint.ap_value
                            Q e o x x p) ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      (carries R S ↔ equal (diag R) S)
```

### `branch_transport_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`s`** (`SameViews`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_diag_row`, `branch_pair_move`, `branch_product`, `branch_same_scale`, `branch_scale`, `views_product`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_total`, `Joint.ap_total`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mpr`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_diagonal_product` → `branch_transport_product`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q S →
          have diag := fun A =>
            ReadThrough
              Q A fun i j => A j i;
          ∀ (i j : X),
            ReadThrough
                Q (diag R) (diag S) i j ↔
              diag
                (ReadThrough
                  Q R S)
                i j
```

### `branch_diagonal_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_axis_pair`, `branch_continue`, `branch_diag_row`, `branch_hit`, `branch_product`, `branch_same_scale`, `branch_scale`, `branch_transport`, `branch_transport_product`, `views_congr`, `views_product`, `views_self`, `views_through`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_star`, `Joint.ap_total`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.ro_real_square`, `Joint.ro_self`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_diagonal_product`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have flip := fun A i j => A j i;
      have diag := fun A =>
        ReadThrough
          Q A (flip A);
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      respects diag ∧
        equal (diag Q) Q ∧
          (∀ (R : X → X → Prop),
              pos R →
                equal (diag R)
                  (ReadThrough
                    Q R R)) ∧
            (∀ (R : X → X → Prop),
                pos R ↔
                  ∃ T,
                    SameViews
                        Q T ∧
                      equal (diag T) R) ∧
              ∀ (R T : X → X → Prop),
                SameViews
                    Q R →
                  root R T → root (diag R) (diag T)
```

### `branch_positive_cancel`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`r`** (`SameViews`), 14. **`s`** (`SameViews`), 15. **`h`** (`Exists`), 16. **`k`** (`Exists`), 17. **`eq`** (`forall`), 18. `i`, 19. `j`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_positive_eq`, `branch_product`, `branch_same_scale`, `branch_scale`, `views_product`, `Joint.am_mul`, `Joint.am_total`, `Joint.pmx_map`, `Joint.ro_real_square`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_factor` → `branch_positive_cancel`

```lean
∀ {X : Type} {Q M D P R S : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q S →
          (∃ z, R z z) →
            (∃ z, S z z) →
              (∀ (i j : X),
                  ReadThrough
                      Q R R i j ↔
                    ReadThrough
                      Q S S i j) →
                ∀ (i j : X), R i j ↔ S i j
```

### `branch_magnitude`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_diagonal_product`, `branch_lift`, `branch_positive_cancel`, `branch_root_scale`, `branch_scale`, `views_congr`, `Joint.am_mul`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_magnitude`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have flip := fun A i j => A j i;
        have diag := fun A =>
          ReadThrough
            Q A (flip A);
        have pos := fun A =>
          SameViews
              Q A ∧
            ∃ z, A z z;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
        ∀ (R : X → X → Prop),
          SameViews
              Q R →
            pos (magnitude R) ∧
              root (diag R) (magnitude R) ∧
                (∀ (T : X → X → Prop), root R T → equal (diag T) (magnitude R)) ∧
                  (∀ (U : X → X → Prop), root (diag R) U → ((∃ z, U z z) ↔ equal (magnitude R) U)) ∧
                    ((∃ z, R z z) ↔ equal (magnitude R) R)
```

### `branch_product_congr`

- **Outer binders**  1. `X`, 2. `Q`, 3. `R`, 4. `S`, 5. `A`, 6. `B`, 7. **`r`** (`forall`), 8. **`s`** (`forall`), 9. `i`, 10. `j`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `ReadThrough`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compare` → `branch_product_congr`

```lean
∀ {X : Type} {Q R S A B : X → X → Prop},
  (∀ (i j : X), R i j ↔ A i j) →
    (∀ (i j : X), S i j ↔ B i j) →
      ∀ (i j : X),
        ReadThrough
            Q R S i j ↔
          ReadThrough
            Q A B i j
```

### `branch_magnitude_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_diagonal_product`, `branch_magnitude`, `branch_positive_cancel`, `branch_positive_product`, `branch_product_congr`, `branch_product_square`, `branch_transport`, `views_product`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_magnitude_product`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have flip := fun A i j => A j i;
        have diag := fun A =>
          ReadThrough
            Q A (flip A);
        have pos := fun A =>
          SameViews
              Q A ∧
            ∃ z, A z z;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have respects := fun F =>
          (∀ (R : X → X → Prop),
              SameViews
                  Q R →
                pos (F R)) ∧
            (∀ (R S : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q S →
                    equal R S → equal (F R) (F S)) ∧
              ∀ (R S : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q S →
                    equal
                      (ReadThrough
                        Q (F R) (F S))
                      (F
                        (ReadThrough
                          Q R S));
        have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
        respects magnitude ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  (equal (magnitude R) (magnitude S) ↔ equal (diag R) (diag S))) ∧
            ∀ (R : X → X → Prop),
              SameViews
                  Q R →
                equal (magnitude R) (magnitude (flip R))
```

### `branch_factor`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_magnitude`, `branch_magnitude_product`, `branch_positive_cancel`, `branch_product_congr`, `branch_transport`, `views_product`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.intro`, `Iff.mp`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_factor`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have flip := fun A i j => A j i;
        have diag := fun A =>
          ReadThrough
            Q A (flip A);
        have pos := fun A =>
          SameViews
              Q A ∧
            ∃ z, A z z;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have respects := fun F =>
          (∀ (R : X → X → Prop),
              SameViews
                  Q R →
                pos (F R)) ∧
            (∀ (R S : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q S →
                    equal R S → equal (F R) (F S)) ∧
              ∀ (R S : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q S →
                    equal
                      (ReadThrough
                        Q (F R) (F S))
                      (F
                        (ReadThrough
                          Q R S));
        have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
        ∀ (F : (X → X → Prop) → X → X → Prop),
          respects F →
            ((∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    equal (F R) (F (flip R))) ↔
                ∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    equal (F R) (F (magnitude R))) ∧
              ((∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    equal (F R) (magnitude R)) ↔
                (∀ (R : X → X → Prop),
                    SameViews
                        Q R →
                      equal (F R) (F (flip R))) ∧
                  ∀ (R : X → X → Prop), pos R → equal (F R) R)
```

### `branch_cancel_table`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `R`, 7. `S`, 8. `T`, 9. `e`, 10. `o`, 11. `f`, 12. **`w`** (`Joint.rw_marked`), 13. **`ee`** (`other`), 14. **`r`** (`SameViews`), 15. **`s`** (`SameViews`), 16. **`t`** (`SameViews`), 17. **`eq`** (`forall`), 18. `i`, 19. `j`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_product`, `branch_same_scale`, `branch_scale`, `views_product`, `Joint.am_cancel`, `Joint.am_mul`, `Joint.am_total`, `Joint.aq_comm`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compare` → `branch_cancel_table`

```lean
∀ {X : Type} {Q M D P R S T : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q R →
        SameViews
            Q S →
          SameViews
              Q T →
            (∀ (i j : X),
                ReadThrough
                    Q R S i j ↔
                  ReadThrough
                    Q R T i j) →
              ∀ (i j : X), S i j ↔ T i j
```

### `branch_read_unit`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `views_product`, `views_right_unit`, `views_self`, `views_through`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_different` → `branch_read_unit`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      ∀ (F : (X → X → Prop) → X → X → Prop), respects F → equal (F Q) Q
```

### `branch_read_power`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `branch_action`, `branch_product`, `branch_read_unit`, `branch_same_scale`, `branch_scale`, `views_product`, `views_self`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_total`, `Joint.pmx_map`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rpow_succ`, `Joint.rpow_zero`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_read_power`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      ∀ (F : (X → X → Prop) → X → X → Prop),
        respects F → ∀ (d : X) (R T : X → X → Prop), level d R T → level d (F R) (F T)
```

### `branch_positive_power`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `d`, 11. `x`, 12. **`w`** (`Joint.rw_marked`), 13. **`ha`** (`Joint.ro_positive`), 14. **`ax`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `Joint.am_mul`, `Joint.am_rev`, `Joint.ro_pos_transfer`, `Joint.ro_times`, `Joint.ro_unit`, `Joint.rpow_induct`, `LocalBook.SameRow`
- **Statement dependencies**  `Joint.ro_positive`, `Joint.rpow_at`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_power_cancel` → `branch_positive_power`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a d x : X},
  Joint.rw_marked
      Q e o f M D P →
    Joint.ro_positive
        Q e o a →
      Joint.rpow_at
          Q e o a d x →
        Joint.ro_positive
          Q e o x
```

### `branch_power_cancel`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `n`, 11. `t`, 12. **`w`** (`Joint.rw_marked`), 13. **`two`** (`Profile.IntrinsicSum`), 14. **`power`** (`Joint.rpow_at`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_add`, `branch_count_row`, `branch_positive_eq`, `branch_positive_power`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_star_axis`, `Joint.am_trans`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.ro_real_square`, `Joint.ro_self`, `Joint.rpow_add_iff`, `Joint.rpow_congr`, `Joint.rpow_induct`, `Joint.rpow_one`, `Joint.rpow_total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Not`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_power_cancel`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d n t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      Joint.rpow_at
          Q e o t n d →
        Joint.rc_count
            Q e o d ∧
          ∀ (a b x y : X),
            Joint.ro_positive
                Q e o a →
              Joint.ro_positive
                  Q e o b →
                Joint.rpow_at
                    Q e o a d x →
                  Joint.rpow_at
                      Q e o b d y →
                    LocalBook.SameRow Q x y →
                      LocalBook.SameRow Q a b
```

### `branch_positive_unique`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `OrbitPlane.Aligned`, `branch_action`, `branch_hit`, `branch_power_cancel`, `branch_same_scale`, `Joint.am_mul`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.ro_real_square`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_positive_unique`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      ∀ (t n d : X),
        Profile.IntrinsicSum Q e e t →
          Joint.rpow_at
              Q e o t n d →
            ∀ (R T U : X → X → Prop), level d R T → level d R U → pos T → pos U → equal T U
```

### `branch_extract`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_feedback`, `branch_lift`, `branch_magnitude`, `branch_magnitude_product`, `branch_path`, `branch_positive_unique`, `branch_power_cancel`, `branch_read_power`, `branch_transport`, `views_congr`, `Joint.ap_value`, `Joint.rc_count`, `Joint.ro_positive`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_extract`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have flip := fun A i j => A j i;
        have diag := fun A =>
          ReadThrough
            Q A (flip A);
        have pos := fun A =>
          SameViews
              Q A ∧
            ∃ z, A z z;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        ∀ (t n d m : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              Profile.IntrinsicSum Q d d m →
                ∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    (∃ T, level m R T) ∧
                      (∀ (T : X → X → Prop),
                          level m R T →
                            ∀ (U : X → X → Prop), pos U ∧ level d (magnitude R) U ↔ equal (diag T) U) ∧
                        (pos R →
                          ∀ (U : X → X → Prop), pos U ∧ level d R U ↔ ∃ T, level m R T ∧ equal (diag T) U)
```

### `branch_edge`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_product_congr`, `views_associate`, `views_congr`, `views_inverse`, `views_product`, `views_right_unit`, `views_self`, `views_through`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_edge`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      (∀ (R S : X → X → Prop),
          SameViews
              Q R →
            SameViews
                Q S →
              ∃ A, edge R S A ∧ ∀ (B : X → X → Prop), edge R S B ↔ equal A B) ∧
        (∀ (R S T A B : X → X → Prop),
            SameViews
                Q R →
              edge R S A →
                edge S T B →
                  edge R T
                    (ReadThrough
                      Q A B)) ∧
          (∀ (R S A B : X → X → Prop),
              SameViews
                  Q R →
                edge R S A →
                  edge S R B →
                    equal
                        (ReadThrough
                          Q A B)
                        Q ∧
                      equal
                        (ReadThrough
                          Q B A)
                        Q) ∧
            ∀ (R T : X → X → Prop),
              SameViews
                  Q R →
                root R T → ∀ (A : X → X → Prop), edge T R A ↔ equal T A
```

### `branch_edge_measure`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_edge`, `branch_product_congr`, `views_congr`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.intro`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_edge_measure`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (F : (X → X → Prop) → X → X → Prop),
        respects F →
          (∀ (R S A : X → X → Prop),
              SameViews
                  Q R →
                edge R S A → edge (F R) (F S) (F A)) ∧
            (∀ (R S U V A B : X → X → Prop),
                SameViews
                    Q R →
                  SameViews
                      Q U →
                    edge R S A → edge U V B → equal (F R) (F U) → (equal (F S) (F V) ↔ equal (F A) (F B))) ∧
              ∀ (R S A B : X → X → Prop),
                SameViews
                    Q R →
                  edge R S A →
                    edge S R B →
                      equal
                          (ReadThrough
                            Q (F A) (F B))
                          Q ∧
                        equal
                          (ReadThrough
                            Q (F B) (F A))
                          Q
```

### `branch_edge_depth`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_edge_measure`, `branch_positive_unique`, `branch_power_cancel`, `branch_read_power`, `branch_read_unit`, `branch_same_scale`, `views_self`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_unit`, `Joint.rc_count`, `Joint.rc_induct`, `Joint.ro_positive`, `Joint.rpow_congr`, `Joint.rpow_move`, `Joint.rpow_succ`, `Joint.rpow_zero`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_edge_depth`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (F : (X → X → Prop) → X → X → Prop),
        respects F →
          ∀ (t n d : X),
            Profile.IntrinsicSum Q e e t →
              Joint.rpow_at
                  Q e o t n d →
                ∀ (R S T U : X → X → Prop),
                  level d R T →
                    level d S U →
                      (equal (F R) (F S) ↔ equal (F T) (F U)) ∧
                        (equal (F R) Q ↔ equal (F T) Q) ∧
                          ∀ (A B : X → X → Prop),
                            edge R T A → edge S U B → equal (F R) (F S) → equal (F A) (F B)
```

### `branch_unit_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`kk`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_compact`, `branch_edge_depth`, `branch_edge_measure`, `branch_positive_cancel`, `branch_read_unit`, `views_congr`, `views_product`, `views_right_unit`, `views_self`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Or`
- **Shortest path**  `complexity_return` → `branch_unit_scale`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have pos := fun A =>
              SameViews
                  Q A ∧
                ∃ z, A z z;
            have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
            have respects := fun F =>
              (∀ (R : X → X → Prop),
                  SameViews
                      Q R →
                    pos (F R)) ∧
                (∀ (R S : X → X → Prop),
                    SameViews
                        Q R →
                      SameViews
                          Q S →
                        equal R S → equal (F R) (F S)) ∧
                  ∀ (R S : X → X → Prop),
                    SameViews
                        Q R →
                      SameViews
                          Q S →
                        equal
                          (ReadThrough
                            Q (F R) (F S))
                          (F
                            (ReadThrough
                              Q R S));
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  move T e a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have level := fun d R T =>
              SameViews
                  Q R ∧
                ∃ x, move R e x ∧ stage d x T;
            have edge := fun R S A =>
              SameViews
                  Q A ∧
                equal
                  (ReadThrough
                    Q R A)
                  S;
            ∀ (F : (X → X → Prop) → X → X → Prop),
              respects F →
                equal
                    (F
                      (State.Links
                        K))
                    Q ∧
                  equal
                      (F
                        (State.Links
                          L))
                      Q ∧
                    ∀ (t n d : X),
                      Profile.IntrinsicSum Q e e t →
                        Joint.rpow_at
                            Q e o t n d →
                          ∀ (R T : X → X → Prop),
                            equal R
                                  (State.Links
                                    K) ∨
                                equal R
                                  (State.Links
                                    L) →
                              level d R T →
                                equal (F T) Q ∧
                                  (∀ (A : X → X → Prop), edge R T A → equal (F A) Q) ∧
                                    ∀ (B : X → X → Prop), edge T R B → equal (F B) Q
```

### `branch_reverse_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_edge_measure`, `branch_positive_cancel`, `branch_product_congr`, `views_congr`, `views_product`, `views_right_unit`, `views_self`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_reverse_scale`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have pos := fun A =>
        SameViews
            Q A ∧
          ∃ z, A z z;
      have respects := fun F =>
        (∀ (R : X → X → Prop),
            SameViews
                Q R →
              pos (F R)) ∧
          (∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal R S → equal (F R) (F S)) ∧
            ∀ (R S : X → X → Prop),
              SameViews
                  Q R →
                SameViews
                    Q S →
                  equal
                    (ReadThrough
                      Q (F R) (F S))
                    (F
                      (ReadThrough
                        Q R S));
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (F : (X → X → Prop) → X → X → Prop),
        respects F →
          ∀ (R S A B : X → X → Prop),
            SameViews
                Q R →
              edge R S A →
                edge S R B → (equal (F A) Q ↔ equal (F R) (F S)) ∧ (equal (F A) (F B) ↔ equal (F R) (F S))
```

### `branch_different`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_edge`, `branch_interface`, `branch_magnitude`, `branch_magnitude_product`, `branch_read_unit`, `branch_reverse_scale`, `views_self`, `Joint.ag_laws.cancel`, `Joint.ag_laws.reversible`, `Joint.ag_rows`, `Joint.am_mul`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.an_group`, `Joint.an_not_two`, `Joint.ra_origin`, `Joint.ro_add`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.ro_unit`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_different`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have flip := fun A i j => A j i;
        have diag := fun A =>
          ReadThrough
            Q A (flip A);
        have pos := fun A =>
          SameViews
              Q A ∧
            ∃ z, A z z;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have magnitude := fun A i j => ∃ B, root A B ∧ diag B i j;
        have edge := fun R S A =>
          SameViews
              Q A ∧
            equal
              (ReadThrough
                Q R A)
              S;
        ∃ t R A B,
          Profile.IntrinsicSum Q e e t ∧
            move R e t ∧
              pos R ∧
                edge Q R A ∧
                  edge R Q B ∧ equal (magnitude R) R ∧ ¬equal R Q ∧ ¬equal (magnitude A) (magnitude B)
```

### `branch_binary`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `t`, 10. **`w`** (`Joint.rw_marked`), 11. **`two`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_count_row`, `branch_cut`, `branch_first`, `Joint.ag_laws.reversible`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_add_zero`, `Joint.rc_null`, `Joint.rc_succ`, `Joint.ro_add`, `Joint.ro_lt_rows`, `Joint.ro_pos_iff`, `Joint.ro_positive`, `Joint.ro_real_square`, `Joint.ro_unit`, `Joint.roc_live`, `Joint.roc_next`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_binary`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f t : X},
  Joint.rw_marked
      Q e o f M D P →
    Profile.IntrinsicSum Q e e t →
      ¬LocalBook.SameRow Q e o ∧
        ∀ (b : X),
          Joint.rc_count
                Q e o b ∧
              Joint.ro_less
                Q e o b t ↔
            LocalBook.SameRow Q b o ∨
              LocalBook.SameRow Q b e
```

### `branch_leaf`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `OrbitPlane.Aligned`, `branch_action`, `branch_same_scale`, `branch_scale`, `views_congr`, `Joint.am_mul`, `Joint.am_refl`, `Joint.rpow_congr`, `Joint.rpow_one`, `Joint.rpow_unique`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_leaf`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      (∀ (R : X → X → Prop),
          SameViews
              Q R →
            ∀ (T : X → X → Prop), level e R T ↔ equal R T) ∧
        ∀ (d : X) (R S T U : X → X → Prop), level d R T → level d S U → equal T U → equal R S
```

### `branch_front`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `d`, 10. `m`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`hd`** (`Joint.rc_count`), 14. **`dd`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_root_scale`, `branch_scale`, `repeat_paired`, `views_table`, `Joint.am_mul`, `Joint.am_zero`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.rpow_add`, `Joint.rpow_add_iff`, `Joint.rpow_total`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`, `Or.inl`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_front`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f d m : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      Joint.rc_count
          Q e o d →
        Profile.IntrinsicSum Q d d m →
          have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
          have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
          have stage := fun d x T =>
            SameViews
                Q T ∧
              ∃ a,
                move T e a ∧
                  Joint.rpow_at
                    Q e o a d x;
          have level := fun d R T =>
            SameViews
                Q R ∧
              ∃ x, move R e x ∧ stage d x T;
          have root := fun A B =>
            SameViews
                Q B ∧
              equal
                (ReadThrough
                  Q B B)
                A;
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∀ (T : X → X → Prop), level m R T ↔ ∃ S, root R S ∧ level d S T
```

### `branch_terminal_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_leaf`, `branch_product`, `views_congr`, `views_product`, `Joint.am_mul`, `Joint.am_total`, `Joint.pmx_map`, `Joint.rpow_product`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compare` → `branch_terminal_product`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      ∀ (d : X) (S T U V : X → X → Prop),
        level d S U →
          level d T V →
            ∀ (A : X → X → Prop),
              level d A
                  (ReadThrough
                    Q U V) ↔
                equal
                  (ReadThrough
                    Q S T)
                  A
```

### `branch_compare`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. `d`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_product_congr`, `branch_terminal_product`, `views_associate`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_compare`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      ∀ (d : X),
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have edge := fun R S A =>
          SameViews
              Q A ∧
            equal
              (ReadThrough
                Q R A)
              S;
        have compare := fun d R U V B =>
          SameViews
              Q B ∧
            level d
              (ReadThrough
                Q R B)
              (ReadThrough
                Q U V);
        ∀ (R S T U V : X → X → Prop),
          SameViews
              Q R →
            root R S →
              root R T → level d S U → level d T V → ∀ (B : X → X → Prop), compare d R U V B ↔ edge S T B
```

### `branch_root_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `branch_action`, `branch_root_scale`, `branch_same_scale`, `branch_scale`, `Joint.am_mul`, `Joint.an_fixed`, `Joint.rr_square_split`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_switch` → `branch_root_test`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      ∀ (R S T : X → X → Prop),
        SameViews
            Q R →
          root R S → root R T → equal S T ∨ ¬equal S T
```

### `branch_switch`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_compact`, `branch_lift`, `branch_mixed`, `branch_product_congr`, `branch_root_test`, `views_associate`, `views_right_unit`, `views_self`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_switch`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have root := fun A B =>
              SameViews
                  Q B ∧
                equal
                  (ReadThrough
                    Q B B)
                  A;
            have edge := fun R S A =>
              SameViews
                  Q A ∧
                equal
                  (ReadThrough
                    Q R A)
                  S;
            ∀ (R S T : X → X → Prop),
              SameViews
                  Q R →
                root R S →
                  root R T →
                    (equal S T ∨ ¬equal S T) ∧
                      ∀ (B : X → X → Prop),
                        edge S T B →
                          (B e e ↔ equal S T) ∧
                            (equal B
                                  (State.Links
                                    L) ↔
                                equal S T) ∧
                              (equal B
                                  (State.Links
                                    K) ↔
                                ¬equal S T)
```

### `branch_leaf_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_leaf`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_leaf_test`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have finds := fun d R P => ∃ U, level d R U ∧ P U;
      ∀ (R : X → X → Prop),
        SameViews
            Q R →
          ∀ (P : (X → X → Prop) → Prop),
            (∀ (A B : X → X → Prop), equal A B → (P A ↔ P B)) → (finds e R P ↔ P R)
```

### `branch_subtree`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_alternatives`, `branch_front`, `branch_leaf`, `branch_lift`, `branch_path`, `branch_power_cancel`, `Joint.am_mul`, `Joint.rc_count`, `Joint.ro_positive`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_subtree`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have finds := fun d R P => ∃ U, level d R U ∧ P U;
        ∀ (R : X → X → Prop),
          SameViews
              Q R →
            ∃ S T,
              root R S ∧
                root R T ∧
                  ¬equal S T ∧
                    (∀ (A : X → X → Prop), root R A → equal S A ∨ equal T A) ∧
                      ∀ (t n d m : X),
                        Profile.IntrinsicSum Q e e t →
                          Joint.rpow_at
                              Q e o t n d →
                            Profile.IntrinsicSum Q d d m →
                              (∃ U, level d S U) ∧
                                (∃ V, level d T V) ∧
                                  (∀ (U : X → X → Prop), level m R U ↔ level d S U ∨ level d T U) ∧
                                    (∀ (U V : X → X → Prop), level d S U → level d T V → ¬equal U V) ∧
                                      ∀ (P : (X → X → Prop) → Prop), finds m R P ↔ finds d S P ∨ finds d T P
```

### `branch_relative`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_binary`, `branch_compare`, `branch_edge`, `branch_switch`, `Joint.am_refl`, `Joint.am_rev`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_relative`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  move T e a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have level := fun d R T =>
              SameViews
                  Q R ∧
                ∃ x, move R e x ∧ stage d x T;
            have root := fun A B =>
              SameViews
                  Q B ∧
                equal
                  (ReadThrough
                    Q B B)
                  A;
            have compare := fun d R U V B =>
              SameViews
                  Q B ∧
                level d
                  (ReadThrough
                    Q R B)
                  (ReadThrough
                    Q U V);
            have bit := fun B b =>
              B e e ∧ LocalBook.SameRow Q b e ∨
                ¬B e e ∧ LocalBook.SameRow Q b o;
            ∀ (t : X),
              Profile.IntrinsicSum Q e e t →
                ∀ (d : X) (R S T U V : X → X → Prop),
                  SameViews
                      Q R →
                    root R S →
                      root R T →
                        level d S U →
                          level d T V →
                            ∃ B b,
                              compare d R U V B ∧
                                bit B b ∧
                                  Joint.rc_count
                                      Q e o b ∧
                                    Joint.ro_less
                                        Q e o b t ∧
                                      (∀ (C : X → X → Prop), compare d R U V C ↔ equal B C) ∧
                                        (∀ (c : X),
                                            bit B c ↔
                                              LocalBook.SameRow Q b c) ∧
                                          (B e e ↔ equal S T) ∧
                                            (LocalBook.SameRow Q b e ↔
                                                equal S T) ∧
                                              (LocalBook.SameRow Q b o ↔
                                                  ¬equal S T) ∧
                                                (equal B
                                                      (State.Links
                                                        L) ↔
                                                    equal S T) ∧
                                                  (equal B
                                                      (State.Links
                                                        K) ↔
                                                    ¬equal S T)
```

### `branch_relative_join`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `branch_compare`, `branch_edge`, `branch_front`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_relative_join`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have compare := fun d R U V B =>
        SameViews
            Q B ∧
          level d
            (ReadThrough
              Q R B)
            (ReadThrough
              Q U V);
      ∀ (d m : X),
        Joint.rc_count
            Q e o d →
          Profile.IntrinsicSum Q d d m →
            ∀ (R U V W A B : X → X → Prop),
              level m R U →
                level m R V →
                  level m R W →
                    compare d R U V A →
                      compare d R V W B →
                        compare d R U W
                          (ReadThrough
                            Q A B)
```

### `branch_cell`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `ReadThrough`, `branch_action`, `branch_entry`, `branch_identify`, `branch_level`, `branch_same_scale`, `repeat_paired`, `views_table`, `Joint.am_inverse`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_total`, `Joint.am_trans`, `Joint.ap_linear`, `Joint.ap_total`, `Joint.ap_unique`, `Joint.ls_inverse`, `Joint.pmx_map`, `Joint.ra_axis`, `Joint.ro_cases`, `Joint.rpow_move`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sc_pair`, `Joint.sx_quiet`, `Contact.Paired`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `SameViews`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_cell`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      ∀ (i j : X),
        ∃ p,
          Joint.ap_value
              Q e o i j p ∧
            ((LocalBook.SameRow Q p o ∧
                ∀ (T : X → X → Prop),
                  SameViews
                      Q T →
                    ¬T i j) ∨
              ¬LocalBook.SameRow Q p o ∧
                ∃ a T,
                  Joint.am_mul
                      Q e o a p e ∧
                    SameViews
                        Q T ∧
                      T i j ∧
                        move T e a ∧
                          (∀ (U : X → X → Prop),
                              SameViews
                                  Q U →
                                (U i j ↔ equal T U)) ∧
                            ∀ (d : X) (R : X → X → Prop),
                              SameViews
                                  Q R →
                                ∀ (x : X),
                                  move R e x →
                                    ((∃ U, level d R U ∧ U i j) ↔
                                      Joint.rpow_at
                                        Q e o a d x))
```

### `branch_row_cases`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. `x`, 11. `y`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `Profile.IntrinsicSum`, `Joint.ag_laws.cancel`, `Joint.ag_laws.inverse`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.an_group`, `Joint.an_swap`, `Joint.ro_cases`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `Joint.rw_marked`, `LocalBook.SameRow`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_faithful` → `branch_row_cases`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    ∀ (x y : X),
      LocalBook.SameRow Q x y ∨
        ¬LocalBook.SameRow Q x y
```

### `branch_occurs`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.right`, `OrbitPlane.Aligned`, `branch_cell`, `branch_row_cases`, `branch_scale`, `Joint.ad_axis`, `Joint.am_mul`, `Joint.am_refl`, `Joint.ap_value`, `Joint.rpow_move`, `Joint.rpow_total`, `Joint.rpow_unique`, `LocalBook.SameRow`, `Exists.casesOn`, `False`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_occurs`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
      ∀ (d : X),
        Joint.rc_count
            Q e o d →
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∀ (i j : X), occurs d R i j ∨ ¬occurs d R i j
```

### `branch_weight`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_binary`, `branch_occurs`, `Joint.am_refl`, `Joint.am_rev`, `Exists.intro`, `Iff.intro`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SameViews`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_weight`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
      have weight := fun d R i j b =>
        occurs d R i j ∧ LocalBook.SameRow Q b e ∨
          ¬occurs d R i j ∧ LocalBook.SameRow Q b o;
      ∀ (t : X),
        Profile.IntrinsicSum Q e e t →
          ∀ (d : X),
            Joint.rc_count
                Q e o d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (i j : X),
                    ∃ b,
                      weight d R i j b ∧
                        Joint.rc_count
                            Q e o b ∧
                          Joint.ro_less
                              Q e o b t ∧
                            ∀ (c : X),
                              weight d R i j c ↔ LocalBook.SameRow Q b c
```

### `branch_bottom`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_leaf_test`, `Joint.am_refl`, `Joint.am_rev`, `Joint.rpow_move`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.trans`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_bottom`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
      ∀ (d : X),
        LocalBook.SameRow Q d e →
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∀ (i j : X), occurs d R i j ↔ R i j
```

### `branch_exclusive_sum`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. **`w`** (`Joint.rw_marked`), 12. `F`, 13. `G`, 14. `H`, 15. **`split`** (`Iff`), 16. **`apart`** (`Not`), 17. **`wa`** (`Or`), 18. **`wb`** (`Or`), 19. `c`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Joint.am_rev`, `Joint.am_trans`, `Joint.an_swap`, `Joint.rc_add_zero`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.rw_marked`, `LocalBook.SameRow`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_additive` → `branch_exclusive_sum`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b : X},
  Joint.rw_marked
      Q e o f M D P →
    ∀ {F G H : Prop},
      (H ↔ F ∨ G) →
        ¬(F ∧ G) →
          F ∧ LocalBook.SameRow Q a e ∨
              ¬F ∧ LocalBook.SameRow Q a o →
            G ∧ LocalBook.SameRow Q b e ∨
                ¬G ∧ LocalBook.SameRow Q b o →
              ∀ (c : X),
                H ∧ LocalBook.SameRow Q c e ∨
                    ¬H ∧ LocalBook.SameRow Q c o ↔
                  Profile.IntrinsicSum Q a b c
```

### `branch_cover`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `Profile.IntrinsicSum`, `branch_root_scale`, `branch_same_scale`, `branch_scale`, `Joint.ag_laws.cancel`, `Joint.am_mul`, `Joint.am_refl`, `Joint.an_group`, `Joint.rr_square_split`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_additive` → `branch_cover`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      ∀ (R S T : X → X → Prop),
        SameViews
            Q R →
          root R S → root R T → ¬equal S T → ∀ (A : X → X → Prop), root R A → equal S A ∨ equal T A
```

### `branch_additive`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_cover`, `branch_exclusive_sum`, `branch_front`, `branch_identify`, `branch_leaf`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_additive`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
      have weight := fun d R i j b =>
        occurs d R i j ∧ LocalBook.SameRow Q b e ∨
          ¬occurs d R i j ∧ LocalBook.SameRow Q b o;
      ∀ (R S T : X → X → Prop),
        SameViews
            Q R →
          root R S →
            root R T →
              ¬equal S T →
                ∀ (d m : X),
                  Joint.rc_count
                      Q e o d →
                    Profile.IntrinsicSum Q d d m →
                      ∀ (i j : X),
                        (occurs m R i j ↔ occurs d S i j ∨ occurs d T i j) ∧
                          ¬(occurs d S i j ∧ occurs d T i j) ∧
                            ∀ (a b : X),
                              weight d S i j a →
                                weight d T i j b →
                                  ∀ (c : X),
                                    weight m R i j c ↔
                                      Profile.IntrinsicSum Q a b c
```

### `branch_fold_sound`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_add`, `branch_additive`, `branch_bottom`, `branch_count_row`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.am_rev`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_null`, `Joint.rc_succ`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_fold_sound`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have root := fun A B =>
        SameViews
            Q B ∧
          equal
            (ReadThrough
              Q B B)
            A;
      have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
      have weight := fun d R i j b =>
        occurs d R i j ∧ LocalBook.SameRow Q b e ∨
          ¬occurs d R i j ∧ LocalBook.SameRow Q b o;
      have fold := fun d R i j c =>
        ∀ (H : X → (X → X → Prop) → X → Prop),
          (∀ (k : X) (A : X → X → Prop) (b : X),
              LocalBook.SameRow Q k e →
                SameViews
                    Q A →
                  A i j ∧ LocalBook.SameRow Q b e ∨
                      ¬A i j ∧ LocalBook.SameRow Q b o →
                    H k A b) →
            (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                Profile.IntrinsicSum Q k k l →
                  SameViews
                      Q A →
                    root A S →
                      root A T →
                        ¬equal S T →
                          H k S a →
                            H k T b →
                              Profile.IntrinsicSum Q a b z →
                                H l A z) →
              H d R c;
      ∀ (d : X) (R : X → X → Prop) (i j c : X),
        fold d R i j c →
          Joint.rc_count
              Q e o d ∧
            weight d R i j c
```

### `branch_fold`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_additive`, `branch_bottom`, `branch_fold_sound`, `branch_power_cancel`, `branch_subtree`, `branch_weight`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.an_group`, `Joint.ro_positive`, `Joint.rpow_induct`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_fold`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have occurs := fun d R i j => ∃ U, level d R U ∧ U i j;
        have weight := fun d R i j b =>
          occurs d R i j ∧ LocalBook.SameRow Q b e ∨
            ¬occurs d R i j ∧ LocalBook.SameRow Q b o;
        have fold := fun d R i j c =>
          ∀ (H : X → (X → X → Prop) → X → Prop),
            (∀ (k : X) (A : X → X → Prop) (b : X),
                LocalBook.SameRow Q k e →
                  SameViews
                      Q A →
                    A i j ∧ LocalBook.SameRow Q b e ∨
                        ¬A i j ∧ LocalBook.SameRow Q b o →
                      H k A b) →
              (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                  Profile.IntrinsicSum Q k k l →
                    SameViews
                        Q A →
                      root A S →
                        root A T →
                          ¬equal S T →
                            H k S a →
                              H k T b →
                                Profile.IntrinsicSum Q a b z →
                                  H l A z) →
                H d R c;
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (i j : X),
                    (∀ (c : X), fold d R i j c ↔ weight d R i j c) ∧
                      ∃ b,
                        fold d R i j b ∧
                          Joint.rc_count
                              Q e o b ∧
                            Joint.ro_less
                                Q e o b t ∧
                              ∀ (c : X),
                                fold d R i j c ↔ LocalBook.SameRow Q b c
```

### `branch_two_questions`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_additive`, `branch_entry`, `branch_fold`, `branch_identify`, `branch_power_cancel`, `branch_scale`, `branch_subtree`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.am_move`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.ap_compat`, `Joint.ap_value`, `Joint.rc_count`, `Joint.ro_less`, `Joint.ro_positive`, `Joint.rpow_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.mp`, `Iff.mpr`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_two_questions`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have fold := fun d R i j c =>
          ∀ (H : X → (X → X → Prop) → X → Prop),
            (∀ (k : X) (A : X → X → Prop) (b : X),
                LocalBook.SameRow Q k e →
                  SameViews
                      Q A →
                    A i j ∧ LocalBook.SameRow Q b e ∨
                        ¬A i j ∧ LocalBook.SameRow Q b o →
                      H k A b) →
              (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                  Profile.IntrinsicSum Q k k l →
                    SameViews
                        Q A →
                      root A S →
                        root A T →
                          ¬equal S T →
                            H k S a →
                              H k T b →
                                Profile.IntrinsicSum Q a b z →
                                  H l A z) →
                H d R c;
        ∀ (R : X → X → Prop),
          SameViews
              Q R →
            ∃ S T,
              root R S ∧
                root R T ∧
                  ¬equal S T ∧
                    ∀ (t n d m : X),
                      Profile.IntrinsicSum Q e e t →
                        Joint.rpow_at
                            Q e o t n d →
                          Profile.IntrinsicSum Q d d m →
                            ∃ j k,
                              fold m R e j e ∧
                                fold d S e j e ∧
                                  fold d T e j o ∧
                                    fold m R e k e ∧
                                      fold d S e k o ∧
                                        fold d T e k e ∧
                                          ¬LocalBook.SameRow Q j k
```

### `branch_witness`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_fold`, `branch_identify`, `branch_level`, `views_congr`, `Joint.am_mul`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_rev`, `Joint.ap_compat`, `Joint.ap_unique`, `Joint.rc_count`, `Joint.ro_less`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.inl`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_witness`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        have finds := fun d R P => ∃ U, level d R U ∧ P U;
        have fold := fun d R i j c =>
          ∀ (H : X → (X → X → Prop) → X → Prop),
            (∀ (k : X) (A : X → X → Prop) (b : X),
                LocalBook.SameRow Q k e →
                  SameViews
                      Q A →
                    A i j ∧ LocalBook.SameRow Q b e ∨
                        ¬A i j ∧ LocalBook.SameRow Q b o →
                      H k A b) →
              (∀ (k l : X) (A S T : X → X → Prop) (a b z : X),
                  Profile.IntrinsicSum Q k k l →
                    SameViews
                        Q A →
                      root A S →
                        root A T →
                          ¬equal S T →
                            H k S a →
                              H k T b →
                                Profile.IntrinsicSum Q a b z →
                                  H l A z) →
                H d R c;
        have table := fun p i j =>
          Joint.ap_value
            Q e o i j p;
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  (∀ (i j p : X),
                      Joint.ap_value
                          Q e o i j p →
                        (fold d R i j e ↔ level d R (table p))) ∧
                    (∀ (U : X → X → Prop),
                        level d R U ↔
                          ∃ j p,
                            Joint.ap_value
                                Q e o e j p ∧
                              fold d R e j e ∧ equal U (table p)) ∧
                      ∀ (P : (X → X → Prop) → Prop),
                        (∀ (U V : X → X → Prop), equal U V → (P U ↔ P V)) →
                          (finds d R P ↔
                            ∃ j p,
                              Joint.ap_value
                                  Q e o e j p ∧
                                fold d R e j e ∧ P (table p))
```

### `branch_change`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `views_congr`, `Exists.casesOn`, `Exists.intro`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_displacement` → `branch_change`

```lean
∀ {X : Type} (Q : X → X → Prop) (e o : X),
  have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
  have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
  have stage := fun d x T =>
    SameViews
        Q T ∧
      ∃ a,
        move T e a ∧
          Joint.rpow_at
            Q e o a d x;
  have level := fun d R T =>
    SameViews
        Q R ∧
      ∃ x, move R e x ∧ stage d x T;
  ∀ (d : X) (R U V : X → X → Prop), level d R U → equal U V → level d R V
```

### `branch_unit_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`)
- **Proof dependencies beyond the statement**  `And.intro`, `Profile.IntrinsicSum`, `views_self`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_unit`, `Joint.rc_induct`, `Joint.rpow_move`, `Joint.rpow_succ`, `Joint.rpow_zero`, `LocalBook.SameRow`, `Exists.intro`, `Iff.rfl`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_unit_return`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
    have stage := fun d x T =>
      SameViews
          Q T ∧
        ∃ a,
          move T e a ∧
            Joint.rpow_at
              Q e o a d x;
    have level := fun d R T =>
      SameViews
          Q R ∧
        ∃ x, move R e x ∧ stage d x T;
    ∀ (d : X),
      Joint.rc_count
          Q e o d →
        level d Q Q
```

### `branch_project`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `branch_feedback`, `Joint.ag_laws.reversible`, `Joint.an_group`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_project`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
    have stage := fun d x T =>
      SameViews
          Q T ∧
        ∃ a,
          move T e a ∧
            Joint.rpow_at
              Q e o a d x;
    have level := fun d R T =>
      SameViews
          Q R ∧
        ∃ x, move R e x ∧ stage d x T;
    ∀ (d m : X),
      Joint.rc_count
          Q e o d →
        Profile.IntrinsicSum Q d d m →
          ∀ (R U : X → X → Prop),
            level m R U ↔
              SameViews
                  Q U ∧
                level d R
                  (ReadThrough
                    Q U U)
```

### `branch_commute`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `U`, 10. `V`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`u`** (`SameViews`), 14. **`v`** (`SameViews`), 15. `i`, 16. `j`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.left`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_product`, `branch_same_scale`, `branch_scale`, `views_product`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_total`, `Joint.aq_comm`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Iff.mpr`, `Not`
- **Statement dependencies**  `ReadThrough`, `SameViews`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `branch_context` → `branch_commute`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X} {U V : X → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      SameViews
          Q U →
        SameViews
            Q V →
          ∀ (i j : X),
            ReadThrough
                Q U V i j ↔
              ReadThrough
                Q V U i j
```

### `branch_displacement`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `OrbitPlane.Aligned`, `branch_action`, `branch_change`, `branch_product`, `branch_same_scale`, `branch_scale`, `branch_terminal_product`, `views_product`, `views_right_unit`, `views_self`, `Joint.am_cancel`, `Joint.am_mul`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_total`, `Joint.aq_comm`, `Joint.pmx_map`, `Joint.rpow_count`, `Joint.rpow_move`, `Joint.rpow_product`, `Joint.rpow_total`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Not`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_displacement`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (d : X) (R U V A : X → X → Prop), level d R U → edge U V A → (level d R V ↔ level d Q A)
```

### `branch_transitive`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_displacement`, `branch_edge`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_transitive`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (d : X) (R U V : X → X → Prop),
        level d R U →
          level d R V → ∃ A, level d Q A ∧ edge U V A ∧ ∀ (B : X → X → Prop), edge U V B ↔ equal A B
```

### `branch_last`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`
- **Proof dependencies beyond the statement**  `And.casesOn`, `Exists.casesOn`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_binary_entry` → `branch_last`

```lean
∀ {X : Type} (Q : X → X → Prop) (e o : X),
  have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
  have stage := fun d x T =>
    SameViews
        Q T ∧
      ∃ a,
        move T e a ∧
          Joint.rpow_at
            Q e o a d x;
  have level := fun d R T =>
    SameViews
        Q R ∧
      ∃ x, move R e x ∧ stage d x T;
  ∀ (d : X) (R U : X → X → Prop),
    level d R U →
      SameViews
        Q U
```

### `branch_involution`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`), 13. **`sq`** (`forall`), 14. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Profile.Bridge`, `branch_compact`, `branch_cover`, `branch_leaf`, `branch_power_cancel`, `branch_project`, `branch_row_cases`, `branch_same_scale`, `branch_scale`, `views_product`, `views_right_unit`, `views_self`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.an_group`, `Joint.pmx_map`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_induct`, `Joint.rpow_move`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Or`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_involution`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  move T e a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have level := fun d R T =>
              SameViews
                  Q R ∧
                ∃ x, move R e x ∧ stage d x T;
            have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
            ∀ (t n d : X),
              Profile.IntrinsicSum Q e e t →
                Joint.rpow_at
                    Q e o t n d →
                  ∀ (A : X → X → Prop),
                    level d Q A →
                      ¬equal A Q →
                        ∀ (H : (X → X → Prop) → Prop),
                          stable H →
                            H A →
                              (∀ (B : X → X → Prop),
                                  SameViews
                                      Q B →
                                    H B →
                                      H
                                        (ReadThrough
                                          Q B B)) →
                                H
                                  (State.Links
                                    K)
```

### `branch_context`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `Profile.Bridge`, `branch_commute`, `branch_last`, `branch_product_congr`, `branch_terminal_product`, `branch_transitive`, `views_associate`, `views_through`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Iff.intro`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_context`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
      have same := fun d F U V =>
        ∀ (A : X → X → Prop),
          level d Q A →
            (F
                (ReadThrough
                  Q A U) ↔
              F
                (ReadThrough
                  Q A V));
      have holds := fun d R F A =>
        ∀ (U : X → X → Prop),
          level d R U →
            (F U ↔
              F
                (ReadThrough
                  Q U A));
      have edge := fun R S A =>
        SameViews
            Q A ∧
          equal
            (ReadThrough
              Q R A)
            S;
      ∀ (d : X) (R U V A : X → X → Prop),
        level d R U →
          level d R V → edge U V A → ∀ (F : (X → X → Prop) → Prop), stable F → (same d F U V ↔ holds d R F A)
```

### `branch_period`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`), 13. **`sq`** (`forall`), 14. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_change`, `branch_context`, `branch_involution`, `branch_last`, `branch_product_congr`, `branch_terminal_product`, `branch_transitive`, `views_associate`, `views_right_unit`, `views_self`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_period`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  move T e a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have level := fun d R T =>
              SameViews
                  Q R ∧
                ∃ x, move R e x ∧ stage d x T;
            have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
            have same := fun d F U V =>
              ∀ (A : X → X → Prop),
                level d Q A →
                  (F
                      (ReadThrough
                        Q A U) ↔
                    F
                      (ReadThrough
                        Q A V));
            have holds := fun d R F A =>
              ∀ (U : X → X → Prop),
                level d R U →
                  (F U ↔
                    F
                      (ReadThrough
                        Q U A));
            ∀ (t n d : X),
              Profile.IntrinsicSum Q e e t →
                Joint.rpow_at
                    Q e o t n d →
                  ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                    stable F →
                      ∀ (U V : X → X → Prop),
                        level d R U →
                          level d R V →
                            same d F U V →
                              ¬equal U V →
                                holds d R F
                                  (State.Links
                                    K)
```

### `branch_leaf_row`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_leaf`, `Joint.am_refl`, `Joint.am_rev`, `Joint.rpow_move`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.trans`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_leaf_row`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      ∀ (d : X),
        LocalBook.SameRow Q d e →
          ∀ (R : X → X → Prop),
            SameViews
                Q R →
              ∀ (U : X → X → Prop), level d R U ↔ equal R U
```

### `branch_root_level`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `branch_change`, `branch_project`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_descent` → `branch_root_level`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
    have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
    have stage := fun d x T =>
      SameViews
          Q T ∧
        ∃ a,
          move T e a ∧
            Joint.rpow_at
              Q e o a d x;
    have level := fun d R T =>
      SameViews
          Q R ∧
        ∃ x, move R e x ∧ stage d x T;
    have root := fun A B =>
      SameViews
          Q B ∧
        equal
          (ReadThrough
            Q B B)
          A;
    ∀ (d m : X),
      Joint.rc_count
          Q e o d →
        Profile.IntrinsicSum Q d d m →
          ∀ (R U V : X → X → Prop), root V U → (level m R U ↔ level d R V)
```

### `branch_decision`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_leaf_row`, `branch_subtree`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.an_group`, `Joint.rpow_induct`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_decision`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
        have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
        have finds := fun d R P => ∃ U, level d R U ∧ P U;
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (F : (X → X → Prop) → Prop),
                    binary d R F → finds d R F ∨ ∀ (U : X → X → Prop), level d R U → ¬F U
```

### `branch_exchange`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`), 13. **`sq`** (`forall`), 14. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `Profile.Bridge`, `branch_cancel_table`, `branch_compact`, `branch_product_square`, `views_product`, `views_right_unit`, `views_self`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.mp`, `Iff.rfl`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rw_marked`, `State.Links`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_exchange`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have root := fun A B =>
              SameViews
                  Q B ∧
                equal
                  (ReadThrough
                    Q B B)
                  A;
            ∀ (U : X → X → Prop),
              SameViews
                  Q U →
                root
                    (ReadThrough
                      Q U U)
                    (ReadThrough
                      Q U
                      (State.Links
                        K)) ∧
                  ¬equal U
                      (ReadThrough
                        Q U
                        (State.Links
                          K))
```

### `branch_lower_stable`

- **Outer binders**  1. `X`, 2. `Q`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_descent` → `branch_lower_stable`

```lean
∀ {X : Type} (Q : X → X → Prop),
  have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
  have root := fun A B =>
    SameViews
        Q B ∧
      equal
        (ReadThrough
          Q B B)
        A;
  have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
  have lower := fun F R => ∃ U, root R U ∧ F U;
  ∀ (F : (X → X → Prop) → Prop), stable (lower F)
```

### `branch_erasure`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_edge`, `branch_exchange`, `branch_last`, `branch_lower_stable`, `branch_product_congr`, `branch_project`, `branch_root_level`, `branch_switch`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_erasure`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
              have stage := fun d x T =>
                SameViews
                    Q T ∧
                  ∃ a,
                    move T e a ∧
                      Joint.rpow_at
                        Q e o a d x;
              have level := fun d R T =>
                SameViews
                    Q R ∧
                  ∃ x, move R e x ∧ stage d x T;
              have root := fun A B =>
                SameViews
                    Q B ∧
                  equal
                    (ReadThrough
                      Q B B)
                    A;
              have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
              have holds := fun d R F A =>
                ∀ (U : X → X → Prop),
                  level d R U →
                    (F U ↔
                      F
                        (ReadThrough
                          Q U A));
              have lower := fun F R => ∃ U, root R U ∧ F U;
              ∀ (d m : X),
                Joint.rc_count
                    Q e o d →
                  Profile.IntrinsicSum Q d d m →
                    ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                      stable F →
                        (holds m R F
                            (State.Links
                              K) ↔
                          ∀ (U : X → X → Prop),
                            level m R U →
                              (F U ↔
                                lower F
                                  (ReadThrough
                                    Q U U)))
```

### `branch_test_pair`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `branch_decision`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.elim`, `Or.inl`, `Or.inr`, `Or.resolve_right`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_test_pair`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
        have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (F G : (X → X → Prop) → Prop),
                    binary d R F →
                      binary d R G →
                        (∀ (U : X → X → Prop), level d R U → (F U ↔ G U)) ∨ ∃ U, level d R U ∧ ¬(F U ↔ G U)
```

### `branch_distinguish`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `branch_product_congr`, `branch_terminal_product`, `branch_test_pair`, `views_self`, `views_through`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_distinguish`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
        have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
        have same := fun d F U V =>
          ∀ (A : X → X → Prop),
            level d Q A →
              (F
                  (ReadThrough
                    Q A U) ↔
                F
                  (ReadThrough
                    Q A V));
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                binary d R F →
                  ∀ (U V : X → X → Prop),
                    level d R U →
                      level d R V →
                        same d F U V ∨
                          ∃ A,
                            level d Q A ∧
                              ¬(F
                                    (ReadThrough
                                      Q A U) ↔
                                  F
                                    (ReadThrough
                                      Q A V))
```

### `branch_exchange_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`), 13. **`sq`** (`forall`), 14. **`miss`** (`Not`), 15. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_exchange`, `branch_power_cancel`, `branch_product_congr`, `branch_project`, `branch_root_level`, `branch_test_pair`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.am_move`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_exchange_test`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          ¬State.Links
                K e e →
            (∀ (x : X),
                Contact.A Q e x →
                  ∃ T,
                    (SameViews
                          Q T ∨
                        ∀ (i j : X), ¬T i j) ∧
                      ∀ (S : X → X → Prop),
                        SameViews
                            Q S →
                          ∀ (i : X),
                            Contact.A Q e i →
                              (S x i ↔
                                ReadThrough
                                  Q T
                                  (ReadThrough
                                    Q S T)
                                  e i)) →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
              have stage := fun d x T =>
                SameViews
                    Q T ∧
                  ∃ a,
                    move T e a ∧
                      Joint.rpow_at
                        Q e o a d x;
              have level := fun d R T =>
                SameViews
                    Q R ∧
                  ∃ x, move R e x ∧ stage d x T;
              have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
              have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
              have holds := fun d R F A =>
                ∀ (U : X → X → Prop),
                  level d R U →
                    (F U ↔
                      F
                        (ReadThrough
                          Q U A));
              ∀ (t n d m : X),
                Profile.IntrinsicSum Q e e t →
                  Joint.rpow_at
                      Q e o t n d →
                    Profile.IntrinsicSum Q d d m →
                      ∀ (R : X → X → Prop),
                        SameViews
                            Q R →
                          ∀ (F : (X → X → Prop) → Prop),
                            binary m R F →
                              holds m R F
                                  (State.Links
                                    K) ∨
                                ∃ U,
                                  level m R U ∧
                                    ¬(F U ↔
                                        F
                                          (ReadThrough
                                            Q U
                                            (State.Links
                                              K)))
```

### `branch_level_lift`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_last`, `branch_root_level`, `branch_subtree`, `Exists.casesOn`, `Exists.intro`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_descent` → `branch_level_lift`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have root := fun A B =>
          SameViews
              Q B ∧
            equal
              (ReadThrough
                Q B B)
              A;
        ∀ (d m : X),
          Joint.rc_count
              Q e o d →
            Profile.IntrinsicSum Q d d m →
              ∀ (R V : X → X → Prop), level d R V → ∃ U, level m R U ∧ root V U
```

### `branch_descent`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`), 17. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_erasure`, `branch_last`, `branch_level_lift`, `branch_lower_stable`, `branch_product_square`, `branch_project`, `branch_root_level`, `branch_terminal_product`, `views_product`, `views_through`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_descent`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              (∀ (x : X),
                  Contact.A Q e x →
                    ∃ T,
                      (SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i : X),
                              Contact.A Q e i →
                                (S x i ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e i)) →
                have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      move T e a ∧
                        Joint.rpow_at
                          Q e o a d x;
                have level := fun d R T =>
                  SameViews
                      Q R ∧
                    ∃ x, move R e x ∧ stage d x T;
                have root := fun A B =>
                  SameViews
                      Q B ∧
                    equal
                      (ReadThrough
                        Q B B)
                      A;
                have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
                have same := fun d F U V =>
                  ∀ (A : X → X → Prop),
                    level d Q A →
                      (F
                          (ReadThrough
                            Q A U) ↔
                        F
                          (ReadThrough
                            Q A V));
                have holds := fun d R F A =>
                  ∀ (U : X → X → Prop),
                    level d R U →
                      (F U ↔
                        F
                          (ReadThrough
                            Q U A));
                have lower := fun F R => ∃ U, root R U ∧ F U;
                ∀ (d m : X),
                  Joint.rc_count
                      Q e o d →
                    Profile.IntrinsicSum Q d d m →
                      ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                        binary m R F →
                          holds m R F
                              (State.Links
                                K) →
                            binary d R (lower F) ∧
                              (∀ (V : X → X → Prop),
                                  level d R V → ∀ (U : X → X → Prop), root V U → (F U ↔ lower F V)) ∧
                                ∀ (U V : X → X → Prop),
                                  level m R U →
                                    level m R V →
                                      (same m F U V ↔
                                        same d (lower F)
                                          (ReadThrough
                                            Q U U)
                                          (ReadThrough
                                            Q V V))
```

### `branch_equal_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`
- **Proof dependencies beyond the statement**  `branch_product_congr`, `Iff.rfl`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_equal_test`

```lean
∀ {X : Type} (Q : X → X → Prop) (e o : X),
  have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
  have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
  have stage := fun d x T =>
    SameViews
        Q T ∧
      ∃ a,
        move T e a ∧
          Joint.rpow_at
            Q e o a d x;
  have level := fun d R T =>
    SameViews
        Q R ∧
      ∃ x, move R e x ∧ stage d x T;
  have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
  have same := fun d F U V =>
    ∀ (A : X → X → Prop),
      level d Q A →
        (F
            (ReadThrough
              Q A U) ↔
          F
            (ReadThrough
              Q A V));
  ∀ (d : X) (F : (X → X → Prop) → Prop), stable F → ∀ (U V : X → X → Prop), equal U V → same d F U V
```

### `branch_faithful`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`ee`** (`other`), 12. **`face`** (`forall`), 13. **`sq`** (`forall`), 14. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `branch_equal_test`, `branch_last`, `branch_period`, `branch_row_cases`, `branch_same_scale`, `branch_scale`, `Joint.am_mul`, `LocalBook.SameRow`, `Exists.casesOn`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_faithful`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        (∀ (i j : X),
            ReadThrough
                Q
                (State.Links
                  K)
                (State.Links
                  K)
                i j ↔
              Q i j) →
          ¬State.Links
                K e e →
            have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
            have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
            have stage := fun d x T =>
              SameViews
                  Q T ∧
                ∃ a,
                  move T e a ∧
                    Joint.rpow_at
                      Q e o a d x;
            have level := fun d R T =>
              SameViews
                  Q R ∧
                ∃ x, move R e x ∧ stage d x T;
            have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
            have same := fun d F U V =>
              ∀ (A : X → X → Prop),
                level d Q A →
                  (F
                      (ReadThrough
                        Q A U) ↔
                    F
                      (ReadThrough
                        Q A V));
            have holds := fun d R F A =>
              ∀ (U : X → X → Prop),
                level d R U →
                  (F U ↔
                    F
                      (ReadThrough
                        Q U A));
            ∀ (t n d : X),
              Profile.IntrinsicSum Q e e t →
                Joint.rpow_at
                    Q e o t n d →
                  ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                    stable F →
                      ¬holds d R F
                            (State.Links
                              K) →
                        ∀ (U V : X → X → Prop), level d R U → level d R V → (same d F U V ↔ equal U V)
```

### `branch_full_cut`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `branch_change`, `branch_last`, `branch_leaf`, `Joint.am_refl`, `Joint.am_unit`, `Joint.an_sum_axis`, `Joint.rc_add_zero`, `Joint.rpow_zero`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_full_cut`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
      have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
      have same := fun d F U V =>
        ∀ (A : X → X → Prop),
          level d Q A →
            (F
                (ReadThrough
                  Q A U) ↔
              F
                (ReadThrough
                  Q A V));
      have cut := fun t n d R F j k q h G =>
        Profile.IntrinsicSum Q j k n ∧
          Joint.rpow_at
              Q e o t j q ∧
            Joint.rpow_at
                Q e o t k h ∧
              binary q R G ∧
                (∀ (U : X → X → Prop), level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                  (∀ (A : X → X → Prop), level q R A → ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                    (∀ (A B : X → X → Prop), level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
                      ∀ (A B U V : X → X → Prop),
                        level q R A → level q R B → level h A U → level h B V → (same d F U V ↔ equal A B);
      ∀ (t n d : X),
        Profile.IntrinsicSum Q e e t →
          Joint.rpow_at
              Q e o t n d →
            ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
              binary d R F →
                (∀ (U V : X → X → Prop), level d R U → level d R V → (same d F U V ↔ equal U V)) →
                  cut t n d R F n o d e F
```

### `branch_raise_cut`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_power_cancel`, `branch_project`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rc_add_step`, `Joint.ro_positive`, `Joint.rpow_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_cutoff` → `branch_raise_cut`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
    have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
    have stage := fun d x T =>
      SameViews
          Q T ∧
        ∃ a,
          move T e a ∧
            Joint.rpow_at
              Q e o a d x;
    have level := fun d R T =>
      SameViews
          Q R ∧
        ∃ x, move R e x ∧ stage d x T;
    have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
    have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
    have same := fun d F U V =>
      ∀ (A : X → X → Prop),
        level d Q A →
          (F
              (ReadThrough
                Q A U) ↔
            F
              (ReadThrough
                Q A V));
    have cut := fun t n d R F j k q h G =>
      Profile.IntrinsicSum Q j k n ∧
        Joint.rpow_at
            Q e o t j q ∧
          Joint.rpow_at
              Q e o t k h ∧
            binary q R G ∧
              (∀ (U : X → X → Prop), level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                (∀ (A : X → X → Prop), level q R A → ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                  (∀ (A B : X → X → Prop), level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
                    ∀ (A B U V : X → X → Prop),
                      level q R A → level q R B → level h A U → level h B V → (same d F U V ↔ equal A B);
    ∀ (t n l d m : X),
      Profile.IntrinsicSum Q e e t →
        Profile.IntrinsicSum Q n e l →
          Joint.rc_count
              Q e o d →
            Profile.IntrinsicSum Q d d m →
              ∀ (R : X → X → Prop) (F H : (X → X → Prop) → Prop),
                (∀ (U : X → X → Prop),
                    level m R U →
                      (F U ↔
                        H
                          (ReadThrough
                            Q U U))) →
                  (∀ (U V : X → X → Prop),
                      level m R U →
                        level m R V →
                          (same m F U V ↔
                            same d H
                              (ReadThrough
                                Q U U)
                              (ReadThrough
                                Q V V))) →
                    ∀ (j k q h : X) (G : (X → X → Prop) → Prop),
                      cut t n d R H j k q h G → ∃ s p, cut t l m R F j s q p G
```

### `branch_cutoff`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`), 17. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `branch_descent`, `branch_equal_test`, `branch_erasure`, `branch_exchange_test`, `branch_faithful`, `branch_full_cut`, `branch_leaf_row`, `branch_power_cancel`, `branch_raise_cut`, `Joint.ad_right`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_induct`, `Joint.rpow_succ`, `Joint.rpow_zero_iff`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_cutoff`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              (∀ (x : X),
                  Contact.A Q e x →
                    ∃ T,
                      (SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i : X),
                              Contact.A Q e i →
                                (S x i ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e i)) →
                have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      move T e a ∧
                        Joint.rpow_at
                          Q e o a d x;
                have level := fun d R T =>
                  SameViews
                      Q R ∧
                    ∃ x, move R e x ∧ stage d x T;
                have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
                have same := fun d F U V =>
                  ∀ (A : X → X → Prop),
                    level d Q A →
                      (F
                          (ReadThrough
                            Q A U) ↔
                        F
                          (ReadThrough
                            Q A V));
                have cut := fun t n d R F j k q h G =>
                  Profile.IntrinsicSum Q j k n ∧
                    Joint.rpow_at
                        Q e o t j q ∧
                      Joint.rpow_at
                          Q e o t k h ∧
                        binary q R G ∧
                          (∀ (U : X → X → Prop), level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                            (∀ (A : X → X → Prop),
                                level q R A → ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                              (∀ (A B : X → X → Prop),
                                  level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
                                ∀ (A B U V : X → X → Prop),
                                  level q R A →
                                    level q R B → level h A U → level h B V → (same d F U V ↔ equal A B);
                ∀ (t n d : X),
                  Profile.IntrinsicSum Q e e t →
                    Joint.rpow_at
                        Q e o t n d →
                      ∀ (R : X → X → Prop),
                        SameViews
                            Q R →
                          ∀ (F : (X → X → Prop) → Prop), binary d R F → ∃ j k q h G, cut t n d R F j k q h G
```

### `branch_context_count`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`), 11. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `branch_last`, `branch_lift`, `branch_path`, `branch_tables`, `Joint.am_refl`, `Joint.rpow_move`, `Concise.NativeIncidencePlane.Origin`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rc_count`, `Joint.ro_less`, `Joint.rpow_at`, `Joint.rw_marked`, `LocalBook.SameRow`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_context_count`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x : X),
          Contact.A Q e x →
            ∃ T,
              (SameViews
                    Q T ∨
                  ∀ (i j : X), ¬T i j) ∧
                ∀ (S : X → X → Prop),
                  SameViews
                      Q S →
                    ∀ (i : X),
                      Contact.A Q e i →
                        (S x i ↔
                          ReadThrough
                            Q T
                            (ReadThrough
                              Q S T)
                            e i)) →
        have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
        have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
        have stage := fun d x T =>
          SameViews
              Q T ∧
            ∃ a,
              move T e a ∧
                Joint.rpow_at
                  Q e o a d x;
        have level := fun d R T =>
          SameViews
              Q R ∧
            ∃ x, move R e x ∧ stage d x T;
        have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
        have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
        have same := fun d F U V =>
          ∀ (A : X → X → Prop),
            level d Q A →
              (F
                  (ReadThrough
                    Q A U) ↔
                F
                  (ReadThrough
                    Q A V));
        have cut := fun t n d R F j k q h G =>
          Profile.IntrinsicSum Q j k n ∧
            Joint.rpow_at
                Q e o t j q ∧
              Joint.rpow_at
                  Q e o t k h ∧
                binary q R G ∧
                  (∀ (U : X → X → Prop), level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                    (∀ (A : X → X → Prop), level q R A → ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                      (∀ (A B : X → X → Prop), level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
                        ∀ (A B U V : X → X → Prop),
                          level q R A → level q R B → level h A U → level h B V → (same d F U V ↔ equal A B);
        have finds := fun d R P => ∃ U, level d R U ∧ P U;
        ∀ (t n d : X),
          Profile.IntrinsicSum Q e e t →
            Joint.rpow_at
                Q e o t n d →
              ∀ (R : X → X → Prop),
                SameViews
                    Q R →
                  ∀ (F : (X → X → Prop) → Prop) (j k q h : X) (G : (X → X → Prop) → Prop),
                    cut t n d R F j k q h G →
                      (finds d R F ↔ finds q R G) ∧
                        (∀ (A : X → X → Prop),
                            level q R A →
                              (∃ U, level h A U) ∧
                                (G A ↔ ∀ (U : X → X → Prop), level h A U → level d R U ∧ F U)) ∧
                          ∃ I,
                            (∀ (i : X),
                                Joint.rc_count
                                    Q e o i →
                                  Joint.ro_less
                                      Q e o i q →
                                    ∃ U, I i U) ∧
                              (∀ (U : X → X → Prop), level d R U ↔ ∃ i, I i U) ∧
                                ∀ (i : X) (U : X → X → Prop),
                                  I i U →
                                    Joint.rc_count
                                        Q e o i ∧
                                      Joint.ro_less
                                          Q e o i q ∧
                                        ∀ (l : X) (V : X → X → Prop),
                                          I l V →
                                            (LocalBook.SameRow Q i l ↔
                                              same d F U V)
```

### `branch_two_coordinates`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`back`** (`forall`), 13. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `branch_coordinates`, `Joint.ag_laws`, `Joint.ag_laws.cancel`, `Joint.ag_laws.inverse`, `Joint.ag_rows`, `Joint.ah_coordinates`, `Joint.am_refl`, `Joint.an_group`, `Joint.hs_negate_pair`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_two_coordinates`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (i j : X),
        Q i j ↔
          State.Links
            L i j) →
      (∀ (t u : X),
          Profile.IntrinsicSum Q t u o ↔
            ∀ (x : X),
              State.Links
                  K t x ↔
                Q u x) →
        have opposite := fun x y =>
          ∃ a b c g,
            Joint.ap_value
                Q e o x e a ∧
              Joint.ap_value
                  Q e o x f b ∧
                Joint.ap_value
                    Q e o y e c ∧
                  Joint.ap_value
                      Q e o y f g ∧
                    Profile.IntrinsicSum Q a c o ∧
                      Profile.IntrinsicSum Q b g o;
        (∀ (x : X),
            ∃ y,
              opposite x y ∧
                ∀ (z : X), opposite x z ↔ LocalBook.SameRow Q y z) ∧
          ∀ (x y : X),
            (opposite x y ↔ Profile.IntrinsicSum Q x y o) ∧
              (opposite x y ↔
                ∀ (i : X),
                  State.Links
                      K x i ↔
                    State.Links
                      L y i)
```

### `branch_reciprocal`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`k`** (`forall`), 14. **`l`** (`forall`), 15. **`back`** (`forall`), 16. **`face`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `act_reciprocal`, `branch_two_coordinates`, `Joint.ac_dual_iff`, `Joint.ac_recip_zero`, `Joint.ac_total`, `Joint.ac_vanish`, `Joint.am_move`, `Joint.am_one_live`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_zero`, `Joint.am_zero_left`, `Joint.an_swap`, `Joint.hs_inverse_flip`, `Joint.po_flip`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or`, `Or.inl`, `Or.inr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.ac_recip`, `Joint.am_mul`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `LocalBook.SameRow`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_reciprocal`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (x y z : X),
          K x y z ↔
            Joint.ac_compact
              Q e o x y z) →
        (∀ (x y z : X),
            L x y z ↔
              Joint.ac_partner
                Q e o x y z) →
          (∀ (i j : X),
              Q i j ↔
                State.Links
                  L i j) →
            (∀ (t u : X),
                Profile.IntrinsicSum Q t u o ↔
                  ∀ (x : X),
                    State.Links
                        K t x ↔
                      Q u x) →
              have opposite := fun x y =>
                ∃ a b c g,
                  Joint.ap_value
                      Q e o x e a ∧
                    Joint.ap_value
                        Q e o x f b ∧
                      Joint.ap_value
                          Q e o y e c ∧
                        Joint.ap_value
                            Q e o y f g ∧
                          Profile.IntrinsicSum Q a c o ∧
                            Profile.IntrinsicSum Q b g o;
              ∀ (x n : X),
                opposite x n →
                  ∀ (y : X),
                    ∃ c b,
                      K x y c ∧
                        L n y b ∧
                          (∀ (a : X), K x y a → LocalBook.SameRow Q a c) ∧
                            (∀ (a : X), L n y a → LocalBook.SameRow Q a b) ∧
                              Joint.ac_recip
                                  Q e o c b ∧
                                Joint.ac_recip
                                    Q e o b c ∧
                                  (LocalBook.SameRow Q c o ↔
                                      State.Links
                                        K x y) ∧
                                    (LocalBook.SameRow Q b o ↔
                                        State.Links
                                          L n y) ∧
                                      ((∀ (p z : X),
                                          Joint.am_mul
                                              Q e o c p z ↔
                                            Joint.am_mul
                                              Q e o b z p) ↔
                                        ¬State.Links
                                            K x y)
```

### `branch_cross_congr`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`, 5. `f`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `Joint.ap_value`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_cross_product` → `branch_cross_congr`

```lean
∀ {X : Type} (Q : X → X → Prop) (e o f : X),
  have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
  have opposite := fun x y =>
    ∃ a b c g,
      Joint.ap_value
          Q e o x e a ∧
        Joint.ap_value
            Q e o x f b ∧
          Joint.ap_value
              Q e o y e c ∧
            Joint.ap_value
                Q e o y f g ∧
              Profile.IntrinsicSum Q a c o ∧
                Profile.IntrinsicSum Q b g o;
  have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
  ∀ (U V : X → X → Prop), equal U V → equal (cross U) (cross V)
```

### `branch_crossing`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_commute`, `branch_compact`, `branch_exchange`, `branch_product_congr`, `branch_two_coordinates`, `views_associate`, `views_congr`, `views_product`, `views_right_unit`, `views_through`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_crossing`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have opposite := fun x y =>
                ∃ a b c g,
                  Joint.ap_value
                      Q e o x e a ∧
                    Joint.ap_value
                        Q e o x f b ∧
                      Joint.ap_value
                          Q e o y e c ∧
                        Joint.ap_value
                            Q e o y f g ∧
                          Profile.IntrinsicSum Q a c o ∧
                            Profile.IntrinsicSum Q b g o;
              have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
              have root := fun A B =>
                SameViews
                    Q B ∧
                  equal
                    (ReadThrough
                      Q B B)
                    A;
              ∀ (U : X → X → Prop),
                SameViews
                    Q U →
                  SameViews
                      Q (cross U) ∧
                    equal (cross U)
                        (ReadThrough
                          Q U
                          (State.Links
                            K)) ∧
                      equal (cross (cross U)) U ∧
                        ¬equal U (cross U) ∧
                          root
                            (ReadThrough
                              Q U U)
                            (cross U)
```

### `branch_paired_reading`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_compact`, `branch_cover`, `branch_cross_congr`, `branch_crossing`, `branch_product_congr`, `views_associate`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.intro`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or.casesOn`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_paired_reading`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have opposite := fun x y =>
                ∃ a b c g,
                  Joint.ap_value
                      Q e o x e a ∧
                    Joint.ap_value
                        Q e o x f b ∧
                      Joint.ap_value
                          Q e o y e c ∧
                        Joint.ap_value
                            Q e o y f g ∧
                          Profile.IntrinsicSum Q a c o ∧
                            Profile.IntrinsicSum Q b g o;
              have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
              have paired := fun U =>
                ReadThrough
                  Q U (cross U);
              ∀ (U : X → X → Prop),
                SameViews
                    Q U →
                  SameViews
                      Q (paired U) ∧
                    equal (paired U)
                        (cross
                          (ReadThrough
                            Q U U)) ∧
                      equal (cross (paired U))
                          (ReadThrough
                            Q U U) ∧
                        ∀ (V : X → X → Prop),
                          SameViews
                              Q V →
                            (equal (cross U) (cross V) ↔ equal U V) ∧
                              (equal (paired U) (paired V) ↔
                                  equal
                                    (ReadThrough
                                      Q U U)
                                    (ReadThrough
                                      Q V V)) ∧
                                (equal (paired U) (paired V) ↔ equal U V ∨ equal (cross U) V)
```

### `branch_factor_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_cross_congr`, `branch_crossing`, `branch_erasure`, `branch_last`, `branch_lower_stable`, `branch_paired_reading`, `branch_project`, `branch_root_level`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_factor_test`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
              have stage := fun d x T =>
                SameViews
                    Q T ∧
                  ∃ a,
                    move T e a ∧
                      Joint.rpow_at
                        Q e o a d x;
              have level := fun d R T =>
                SameViews
                    Q R ∧
                  ∃ x, move R e x ∧ stage d x T;
              have root := fun A B =>
                SameViews
                    Q B ∧
                  equal
                    (ReadThrough
                      Q B B)
                    A;
              have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
              have holds := fun d R F A =>
                ∀ (U : X → X → Prop),
                  level d R U →
                    (F U ↔
                      F
                        (ReadThrough
                          Q U A));
              have lower := fun F R => ∃ U, root R U ∧ F U;
              have opposite := fun x y =>
                ∃ a b c g,
                  Joint.ap_value
                      Q e o x e a ∧
                    Joint.ap_value
                        Q e o x f b ∧
                      Joint.ap_value
                          Q e o y e c ∧
                        Joint.ap_value
                            Q e o y f g ∧
                          Profile.IntrinsicSum Q a c o ∧
                            Profile.IntrinsicSum Q b g o;
              have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
              have paired := fun U =>
                ReadThrough
                  Q U (cross U);
              have factors := fun d R F =>
                ∃ G, stable G ∧ ∀ (U : X → X → Prop), level d R U → (F U ↔ G (paired U));
              ∀ (d m : X),
                Joint.rc_count
                    Q e o d →
                  Profile.IntrinsicSum Q d d m →
                    ∀ (R : X → X → Prop) (F : (X → X → Prop) → Prop),
                      stable F →
                        (factors m R F ↔ ∀ (U : X → X → Prop), level m R U → (F U ↔ F (cross U))) ∧
                          (factors m R F ↔
                              holds m R F
                                (State.Links
                                  K)) ∧
                            (factors m R F ↔
                              ∀ (A : X → X → Prop),
                                level d R A → ∀ (U : X → X → Prop), root A U → (F U ↔ lower F A))
```

### `branch_cross_product`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_commute`, `branch_compact`, `branch_cross_congr`, `branch_crossing`, `branch_paired_reading`, `branch_product_congr`, `views_associate`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.rfl`, `Iff.symm`, `Iff.trans`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rw_marked`, `State.Links`, `Exists`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `branch_cross_product`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
              have root := fun A B =>
                SameViews
                    Q B ∧
                  equal
                    (ReadThrough
                      Q B B)
                    A;
              have opposite := fun x y =>
                ∃ a b c g,
                  Joint.ap_value
                      Q e o x e a ∧
                    Joint.ap_value
                        Q e o x f b ∧
                      Joint.ap_value
                          Q e o y e c ∧
                        Joint.ap_value
                            Q e o y f g ∧
                          Profile.IntrinsicSum Q a c o ∧
                            Profile.IntrinsicSum Q b g o;
              have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
              have paired := fun U =>
                ReadThrough
                  Q U (cross U);
              ∀ (A S : X → X → Prop),
                SameViews
                    Q A →
                  SameViews
                      Q S →
                    equal
                        (ReadThrough
                          Q (cross S) (cross A))
                        (ReadThrough
                          Q S A) ∧
                      ∀ (U : X → X → Prop),
                        root A U →
                          equal (paired U) (cross A) ∧
                            equal
                              (ReadThrough
                                Q U
                                (ReadThrough
                                  Q S U))
                              (ReadThrough
                                Q (cross S) (cross A))
```

### `branch_direct_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`), 17. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `branch_cross_product`, `branch_last`, `branch_level_lift`, `branch_product_congr`, `branch_project`, `branch_root_level`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rc_count`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_direct_return`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              (∀ (x : X),
                  Contact.A Q e x →
                    ∃ T,
                      (SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i : X),
                              Contact.A Q e i →
                                (S x i ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e i)) →
                have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      move T e a ∧
                        Joint.rpow_at
                          Q e o a d x;
                have level := fun d R T =>
                  SameViews
                      Q R ∧
                    ∃ x, move R e x ∧ stage d x T;
                have root := fun A B =>
                  SameViews
                      Q B ∧
                    equal
                      (ReadThrough
                        Q B B)
                      A;
                have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                have opposite := fun x y =>
                  ∃ a b c g,
                    Joint.ap_value
                        Q e o x e a ∧
                      Joint.ap_value
                          Q e o x f b ∧
                        Joint.ap_value
                            Q e o y e c ∧
                          Joint.ap_value
                              Q e o y f g ∧
                            Profile.IntrinsicSum Q a c o ∧
                              Profile.IntrinsicSum Q b g o;
                have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
                have paired := fun U =>
                  ReadThrough
                    Q U (cross U);
                have factors := fun d R F =>
                  ∃ G, stable G ∧ ∀ (U : X → X → Prop), level d R U → (F U ↔ G (paired U));
                have finds := fun d R P => ∃ U, level d R U ∧ P U;
                ∀ (d m : X),
                  Joint.rc_count
                      Q e o d →
                    Profile.IntrinsicSum Q d d m →
                      ∀ (R S : X → X → Prop),
                        SameViews
                            Q S →
                          ∀ (i j : X),
                            (factors m R fun U =>
                                ReadThrough
                                  Q U
                                  (ReadThrough
                                    Q S U)
                                  i j) ∧
                              ((finds m R fun U =>
                                    ReadThrough
                                      Q U
                                      (ReadThrough
                                        Q S U)
                                      i j) ↔
                                  finds d R fun A =>
                                    ReadThrough
                                      Q (cross S) (cross A) i j) ∧
                                ∀ (A : X → X → Prop),
                                  level d R A →
                                    (∃ U, root A U) ∧
                                      ∀ (U : X → X → Prop),
                                        root A U →
                                          level m R U ∧
                                            (ReadThrough
                                                Q U
                                                (ReadThrough
                                                  Q S U)
                                                i j ↔
                                              ReadThrough
                                                Q (cross S) (cross A) i j)
```

### `branch_binary_entry`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `Profile.IntrinsicSum`, `branch_bottom`, `branch_last`, `branch_occurs`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_count`, `Joint.rc_null`, `Joint.rc_succ`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_binary_entry`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
      have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
      ∀ (d : X) (R : X → X → Prop) (i j : X), binary d R fun U => U i j
```

### `branch_visible_entry`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`), 17. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `branch_binary_entry`, `branch_crossing`, `branch_distinguish`, `branch_factor_test`, `branch_faithful`, `branch_identify`, `branch_power_cancel`, `branch_project`, `branch_root_level`, `Joint.ad_right`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.am_move`, `Joint.am_mul`, `Joint.am_one_left`, `Joint.am_refl`, `Joint.am_total`, `Joint.am_unit`, `Joint.an_group`, `Joint.an_sum_axis`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rpow_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.mpr`, `Or.resolve_left`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.ap_value`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_visible_entry`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              (∀ (x : X),
                  Contact.A Q e x →
                    ∃ T,
                      (SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i : X),
                              Contact.A Q e i →
                                (S x i ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e i)) →
                have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      move T e a ∧
                        Joint.rpow_at
                          Q e o a d x;
                have level := fun d R T =>
                  SameViews
                      Q R ∧
                    ∃ x, move R e x ∧ stage d x T;
                have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                have same := fun d F U V =>
                  ∀ (A : X → X → Prop),
                    level d Q A →
                      (F
                          (ReadThrough
                            Q A U) ↔
                        F
                          (ReadThrough
                            Q A V));
                have opposite := fun x y =>
                  ∃ a b c g,
                    Joint.ap_value
                        Q e o x e a ∧
                      Joint.ap_value
                          Q e o x f b ∧
                        Joint.ap_value
                            Q e o y e c ∧
                          Joint.ap_value
                              Q e o y f g ∧
                            Profile.IntrinsicSum Q a c o ∧
                              Profile.IntrinsicSum Q b g o;
                have cross := fun U i j => ∃ x, opposite i x ∧ U x j;
                have paired := fun U =>
                  ReadThrough
                    Q U (cross U);
                have factors := fun d R F =>
                  ∃ G, stable G ∧ ∀ (U : X → X → Prop), level d R U → (F U ↔ G (paired U));
                ∀ (t n d m : X),
                  Profile.IntrinsicSum Q e e t →
                    Joint.rpow_at
                        Q e o t n d →
                      Profile.IntrinsicSum Q d d m →
                        ∀ (R U : X → X → Prop),
                          level m R U →
                            ∃ j,
                              U e j ∧
                                level m R (cross U) ∧
                                  ¬cross U e j ∧
                                    (¬factors m R fun V => V e j) ∧
                                      (∀ (V W : X → X → Prop),
                                          level m R V →
                                            level m R W → (same m (fun A => A e j) V W ↔ equal V W)) ∧
                                        ∀ (V W : X → X → Prop),
                                          level m R V →
                                            level m R W →
                                              ¬equal V W →
                                                ∃ A,
                                                  level m Q A ∧
                                                    ¬(ReadThrough
                                                          Q A V e j ↔
                                                        ReadThrough
                                                          Q A W e j)
```

### `branch_single_context`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.left`, `And.right`, `branch_cancel_table`, `branch_commute`, `branch_equal_test`, `branch_last`, `branch_terminal_product`, `branch_transitive`, `views_through`, `Exists.casesOn`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.trans`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`
- **Shortest path**  `complexity_return` → `branch_exact_return` → `branch_single_context`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
      have same := fun d F U V =>
        ∀ (A : X → X → Prop),
          level d Q A →
            (F
                (ReadThrough
                  Q A U) ↔
              F
                (ReadThrough
                  Q A V));
      ∀ (d : X) (R : X → X → Prop) (F : (X → X → Prop) → Prop),
        stable F →
          ∀ (A : X → X → Prop),
            level d R A →
              F A →
                (∀ (B : X → X → Prop), level d R B → F B → equal A B) →
                  ∀ (U V : X → X → Prop), level d R U → level d R V → (same d F U V ↔ equal U V)
```

### `branch_return_entry`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. **`w`** (`Joint.rw_marked`), 10. **`ee`** (`other`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_binary_entry`, `branch_last`, `branch_leaf`, `branch_product_congr`, `views_product`, `Joint.pmx_map`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `Iff.mpr`, `Iff.rfl`
- **Statement dependencies**  `And`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_exact_return` → `branch_return_entry`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
      have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
      have stage := fun d x T =>
        SameViews
            Q T ∧
          ∃ a,
            move T e a ∧
              Joint.rpow_at
                Q e o a d x;
      have level := fun d R T =>
        SameViews
            Q R ∧
          ∃ x, move R e x ∧ stage d x T;
      have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
      have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
      have ask := fun S j U =>
        ReadThrough
          Q U
          (ReadThrough
            Q S U)
          e j;
      ∀ (d : X) (R S : X → X → Prop),
        SameViews
            Q S →
          ∀ (j : X), binary d R (ask S j)
```

### `branch_exact_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `K`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`ee`** (`other`), 13. **`back`** (`forall`), 14. **`face`** (`forall`), 15. **`sq`** (`forall`), 16. **`miss`** (`Not`), 17. **`supply`** (`forall`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `Profile.Bridge`, `branch_cancel_table`, `branch_cross_product`, `branch_descent`, `branch_direct_return`, `branch_erasure`, `branch_factor_test`, `branch_full_cut`, `branch_identify`, `branch_last`, `branch_power_cancel`, `branch_project`, `branch_raise_cut`, `branch_return_entry`, `branch_single_context`, `views_product`, `Joint.ap_value`, `Joint.pmx_map`, `Joint.rc_count`, `Joint.ro_positive`, `Joint.rw_grid`, `Joint.rw_step`, `Joint.sx_quiet`, `LocalBook.SameRow`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`, `Iff.rfl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ReadThrough`, `SameViews`, `Joint.rpow_at`, `Joint.rw_marked`, `State.Links`, `Contact.A`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `branch_exact_return`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    Q e e →
      (∀ (i j : X),
          Q i j ↔
            State.Links
              L i j) →
        (∀ (t u : X),
            Profile.IntrinsicSum Q t u o ↔
              ∀ (x : X),
                State.Links
                    K t x ↔
                  Q u x) →
          (∀ (i j : X),
              ReadThrough
                  Q
                  (State.Links
                    K)
                  (State.Links
                    K)
                  i j ↔
                Q i j) →
            ¬State.Links
                  K e e →
              (∀ (x : X),
                  Contact.A Q e x →
                    ∃ T,
                      (SameViews
                            Q T ∨
                          ∀ (i j : X), ¬T i j) ∧
                        ∀ (S : X → X → Prop),
                          SameViews
                              Q S →
                            ∀ (i : X),
                              Contact.A Q e i →
                                (S x i ↔
                                  ReadThrough
                                    Q T
                                    (ReadThrough
                                      Q S T)
                                    e i)) →
                have equal := fun A B => ∀ (i j : X), A i j ↔ B i j;
                have move := fun A i j => ∀ (k : X), A i k ↔ Q j k;
                have stage := fun d x T =>
                  SameViews
                      Q T ∧
                    ∃ a,
                      move T e a ∧
                        Joint.rpow_at
                          Q e o a d x;
                have level := fun d R T =>
                  SameViews
                      Q R ∧
                    ∃ x, move R e x ∧ stage d x T;
                have stable := fun F => ∀ (U V : X → X → Prop), equal U V → (F U ↔ F V);
                have binary := fun d R F => stable F ∧ ∀ (U : X → X → Prop), level d R U → F U ∨ ¬F U;
                have same := fun d F U V =>
                  ∀ (A : X → X → Prop),
                    level d Q A →
                      (F
                          (ReadThrough
                            Q A U) ↔
                        F
                          (ReadThrough
                            Q A V));
                have cut := fun t n d R F j k q h G =>
                  Profile.IntrinsicSum Q j k n ∧
                    Joint.rpow_at
                        Q e o t j q ∧
                      Joint.rpow_at
                          Q e o t k h ∧
                        binary q R G ∧
                          (∀ (U : X → X → Prop), level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
                            (∀ (A : X → X → Prop),
                                level q R A → ∀ (U : X → X → Prop), level h A U → (F U ↔ G A)) ∧
                              (∀ (A B : X → X → Prop),
                                  level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
                                ∀ (A B U V : X → X → Prop),
                                  level q R A →
                                    level q R B → level h A U → level h B V → (same d F U V ↔ equal A B);
                have root := fun A B =>
                  SameViews
                      Q B ∧
                    equal
                      (ReadThrough
                        Q B B)
                      A;
                have lower := fun F R => ∃ U, root R U ∧ F U;
                have ask := fun S j U =>
                  ReadThrough
                    Q U
                    (ReadThrough
                      Q S U)
                    e j;
                ∀ (t n l d m : X),
                  Profile.IntrinsicSum Q e e t →
                    Joint.rpow_at
                        Q e o t n d →
                      Profile.IntrinsicSum Q n e l →
                        Profile.IntrinsicSum Q d d m →
                          ∀ (R S : X → X → Prop),
                            SameViews
                                Q S →
                              ∀ (U : X → X → Prop),
                                level m R U →
                                  ∃ j,
                                    ask S j U ∧
                                      binary m R (ask S j) ∧
                                        ∃ k h, cut t l m R (ask S j) n k d h (lower (ask S j))
```
