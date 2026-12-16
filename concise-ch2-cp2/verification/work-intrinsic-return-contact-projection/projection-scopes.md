# Dependency scopes

Counts overlap. Each row is recomputed by following the direct dependencies of the indicated roots in the [saved graph](projection-audit.json.gz). The concrete example roots are excluded from the abstract closure.

| Roots | Declarations | Proofs |
|---|---:|---:|
| cpx_datum rdr_datum oc_datum cf_datum | 46 | 0 |
| uc_datum | 35 | 0 |
| cf_datum | 34 | 0 |
| oc_datum | 32 | 0 |
| uc_base | 33 | 0 |
| mt_no_cover | 147 | 87 |
| mt_not_still | 149 | 87 |
| mt_origin mt_intersection | 208 | 139 |
| mt_gain mt_growth_iff | 1,049 | 800 |
| mt_equivalent mt_exact | 1,056 | 802 |
| mt_solution mt_equation | 7,027 | 5,454 |
| mt_tower | 7,040 | 5,464 |
| mt_record | 7,039 | 5,461 |
| mt_freeze | 6,612 | 5,119 |
| scp_change scp_roles | 214 | 141 |
| scp_history | 6,566 | 5,079 |
| scp_tower | 7,050 | 5,472 |
| scp_some scp_every scp_discharge | 7,039 | 5,461 |
| uc_plane uc_roots | 961 | 729 |
| uc_local | 231 | 159 |
| uc_same_actions | 1,039 | 792 |
| uc_mixed | 438 | 323 |
| uc_commute | 540 | 396 |
| uc_scalar | 786 | 602 |
| uc_trials uc_equivalent uc_pairs | 1,117 | 858 |
| uc_marked uc_exact | 1,144 | 883 |
| uc_solution uc_equation | 7,080 | 5,504 |
| uc_bridges uc_exact_action uc_line_fixed uc_detect | 7,380 | 5,730 |
| uc_tower | 7,092 | 5,513 |
| uc_record uc_membership | 7,440 | 5,773 |
| cf_marks | 134 | 70 |
| cf_turns cf_origin | 168 | 102 |
| cf_unmarked | 263 | 172 |
| cf_addition cf_opposite | 336 | 229 |
| cf_loop_base | 381 | 265 |
| cf_period cf_twice | 475 | 347 |
| cf_square cf_commute | 374 | 273 |
| cf_cases | 540 | 402 |
| cf_marked | 568 | 427 |
| cf_marked cf_exact | 583 | 440 |
| cf_dynamics cf_orientation | 1,183 | 914 |
| cf_normalize | 1,218 | 946 |
| cf_equation cf_solution | 7,185 | 5,596 |
| cf_fixed | 7,189 | 5,600 |
| cf_tower | 7,190 | 5,601 |
| cf_membership cf_record | 7,199 | 5,605 |
| cf_register | 7,193 | 5,599 |
| oc_preimage oc_target oc_trials oc_pin | 62 | 19 |
| oc_of_trials | 219 | 135 |
| aw_direct | 194 | 123 |
| oc_source | 285 | 191 |
| oc_marked | 525 | 388 |
| oc_share oc_rigid | 1,199 | 927 |
| sq_test | 1,297 | 1,015 |
| sq_return | 1,300 | 1,018 |
| oc_exact | 1,352 | 1,062 |
| oc_equation oc_solution | 7,253 | 5,658 |
| oc_select oc_names | 7,268 | 5,673 |
| oc_both oc_again | 7,272 | 5,671 |
| oc_point | 7,282 | 5,681 |
| oc_tower | 7,305 | 5,698 |
| oc_membership oc_record | 7,285 | 5,684 |
| oc_freeze pc_duplicate | 7,299 | 5,688 |
| rdr_datum | 32 | 0 |
| rg_target rg_keep_axis | 42 | 9 |
| rg_empty | 119 | 62 |
| rg_turns rg_pin rg_trials | 189 | 112 |
| rdr_geometry | 238 | 148 |
| rg_two_any rg_exact_row | 240 | 155 |
| rdr_calibration | 512 | 374 |
| rdr_marked | 574 | 428 |
| rdr_alternatives rdr_growth | 1,169 | 896 |
| pl_return | 1,308 | 1,026 |
| rdr_exact | 1,389 | 1,093 |
| rdr_equation rdr_solution rdr_observe | 7,299 | 5,697 |
| rdr_ticks | 6,637 | 5,142 |
| rdr_tower | 7,349 | 5,735 |
| rdr_record rdr_membership | 7,330 | 5,722 |
| rdr_bad_mark | 10,307 | 7,972 |
| rdr_inhabited | 10,264 | 7,933 |
| cpx_datum | 31 | 0 |
| pmv_reflect pmv_bridge | 78 | 29 |
| cpx_project | 66 | 24 |
| cpx_visible | 165 | 104 |
| cpx_read | 201 | 127 |
| cpx_base_iff | 412 | 295 |
| cpx_marked | 613 | 458 |
| phl_iff | 444 | 325 |
| phl_chart | 7,156 | 5,584 |
| phl_motion | 1,316 | 1,028 |
| phl_marked | 1,410 | 1,112 |
| cpx_witness | 1,351 | 1,054 |
| cpx_compare | 99 | 41 |
| cpx_exact | 1,459 | 1,150 |
| cpx_solution cpx_equation | 7,357 | 5,743 |
| cpx_tower | 7,411 | 5,785 |
| cpx_record cpx_membership | 7,393 | 5,773 |
| cpx_inhabited | 10,324 | 7,981 |
| uc_uniform | 1,114 | 856 |
| uc_skew_iff | 794 | 609 |
| All abstract roots | 8,019 | 6,249 |
| rf_solution alone | 52 | 0 |
| cf_inhabited including its model | 10,131 | 7,814 |
| oc_inhabited including its model | 10,223 | 7,899 |
| cf_global cf_one_solution including their witness | 10,134 | 7,817 |

## What enters the solution rule

The 52 declarations used to express `rf_solution` are listed here. The checker also verifies that the successive input predicates exclude the cubic definitions, recovered chart, natural numbers, Booleans and temperature response.

| Name | Module | Kind |
|---|---|---|
| And | Init.Prelude | inductive |
| intro | Init.Prelude | constructor |
| Bridge | NativeProfileBridge | inductive |
| Bridge.mk | NativeProfileBridge | constructor |
| Dilation | NativeFrameDilation | inductive |
| Dilation.mk | NativeFrameDilation | constructor |
| Thin | NativeDirectionPanel | definition |
| Parallel | NativeGenerationShiftCore | inductive |
| Parallel.mk | NativeGenerationShiftCore | constructor |
| ProbeHit | NativeGenerationProbesCore | definition |
| Aligned | NativePencilOrbitBase | definition |
| DistinctAxis | NativeStateSymmetryAcross | definition |
| ev_link | ReturnExposureBase | definition |
| ev_step | ReturnExposureBase | definition |
| ev_test | ReturnExposureBase | definition |
| ir_carry | IntrinsicRowsCarryBase | definition |
| pj_axis | ReturnProjectivityFrame | definition |
| rf_action | ReturnReflexAction | definition |
| rf_axis | ReturnReflexOffset | definition |
| rf_cycle | ReturnReflexCycle | definition |
| rf_exact | ReturnReflexContact | definition |
| rf_gauge | ReturnReflexGauge | definition |
| rf_inverse | ReturnReflexReverse | definition |
| rf_law | ReturnReflexGauge | definition |
| rf_other | ReturnReflexSolution | definition |
| rf_partner | ReturnReflexReverse | definition |
| rf_reproduce | ReturnReflexRead | definition |
| rf_silent_image | ReturnReflexContact | definition |
| rf_solution | ReturnReflexSolution | definition |
| rf_value | ReturnReflexAction | definition |
| sc_base | SymmetryCoreBase | definition |
| sc_pair | SymmetryCorePair | definition |
| sc_shift | SymmetryCoreShift | definition |
| sc_turn | SymmetryCorePair | definition |
| sx_quiet | SymmetryTrackHidden | definition |
| LineMotion | NativeTotalPairs | definition |
| SameRow | NativePolarNames | definition |
| Origin | NativeRadial | definition |
| Radial | NativeRadial | definition |
| Same | NativeIncidenceGrid | definition |
| Eq | Init.Prelude | inductive |
| refl | Init.Prelude | constructor |
| Exists | Init.Core | inductive |
| intro | Init.Core | constructor |
| False | Init.Prelude | inductive |
| Iff | Init.Core | inductive |
| intro | Init.Core | constructor |
| Ne | Init.Core | definition |
| Not | Init.Prelude | definition |
| Or | Init.Prelude | inductive |
| inl | Init.Prelude | constructor |
| inr | Init.Prelude | constructor |

## What enters the datum

The table lists every declaration needed to form the input proposition. Its terms contain no choice of scalar field, formula for the kernels or family list.

| Name | Module | Kind |
|---|---|---|
| And | Init.Prelude | inductive |
| Eq | Init.Prelude | inductive |
| Exists | Init.Core | inductive |
| False | Init.Prelude | inductive |
| Iff | Init.Core | inductive |
| Not | Init.Prelude | definition |
| Or | Init.Prelude | inductive |
| intro | Init.Prelude | constructor |
| refl | Init.Prelude | constructor |
| intro | Init.Core | constructor |
| intro | Init.Core | constructor |
| inl | Init.Prelude | constructor |
| inr | Init.Prelude | constructor |
| Origin | NativeRadial | definition |
| Radial | NativeRadial | definition |
| Same | NativeIncidenceGrid | definition |
| SameRow | NativePolarNames | definition |
| Parallel | NativeGenerationShiftCore | inductive |
| Aligned | NativePencilOrbitBase | definition |
| Parallel.mk | NativeGenerationShiftCore | constructor |
| Chain | NativeStateSymmetryGroup | definition |
| LineMotion | NativeTotalPairs | definition |
| co_overlap | ReturnCoTest | definition |
| cpx_base | ReturnContactBase | definition |
| cpx_datum | ReturnContactDatum | definition |
| ex_shift | ReturnExcProjection | definition |
| pmv_keep | ReturnPositiveLabDatum | definition |
| pmv_pair | ReturnPositiveLabMotion | definition |
| pmv_turn | ReturnPositiveLabDatum | definition |
| rg_recur | ReturnReadingCentre | definition |
| sx_quiet | SymmetryTrackHidden | definition |

## The structure in the input

### Parallel

~~~lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x : X), ∃ y, M x y) →
    (∀ (y : X), ∃ x, M x y) →
      (∀ {k x y u v : X},
          ¬Concise.NativeIncidencePlane.Origin Q k →
            M x u →
              M y v →
                (Concise.NativeIncidencePlane.Same Q k x y ↔ Concise.NativeIncidencePlane.Same Q k u v)) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M
~~~


## Definitions that express the datum

### Concise.NativeIncidencePlane.Origin

~~~lean
fun {X} P x => ∀ (y : X), ¬P x y
~~~

### Concise.NativeIncidencePlane.Radial

~~~lean
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
~~~

### Concise.NativeIncidencePlane.Same

~~~lean
fun {X} P e x y => ∀ (w : X), Concise.NativeIncidencePlane.Radial P e w → (P x w ↔ P y w)
~~~

### Concise.NativeIncidenceDiagram.LocalBook.SameRow

~~~lean
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
~~~

### Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned

~~~lean
fun {X} Q x y =>
  ∃ z, Concise.NativeIncidencePlane.Radial Q x z ∧ Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z y
~~~

### Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain

~~~lean
fun {X} D M x z => ∃ y, D x y ∧ M y z
~~~

### Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion

~~~lean
fun {X} Q T =>
  (∀ (x : X), ∃ y, T x y) ∧
    (∀ (y : X), ∃ x, T x y) ∧
      ∀ {x y : X},
        T x y →
          ∀ (k : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k x ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q k y
~~~

### co_overlap

~~~lean
fun {X} Q D H =>
  ∃ x y z k,
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          D H)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          D H)
        x y ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            D D)
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
            H H)
          x z ∧
        Q y k ∧ Q z k
~~~

### cpx_base

~~~lean
fun {X} Q e o M =>
  (∀ (x y : X), Q x y → Q y x) ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ex_shift
        Q e o M ∧
      ∃ f D,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
            Q e f ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_turn
              Q D f e ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_keep
                Q e o D ∧
              ∀ (x : X),
                Q x e →
                  ∃ V,
                    ∀ (y : X),
                      Q y e →
                        Concise.NativeIncidencePlane.Same Q f x y →
                          ∃ b,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_turn
                                Q V y b ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b
~~~

### cpx_datum

~~~lean
fun {X} Q =>
  ∃ e o M,
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.cpx_base
        Q e o M ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rg_recur
          Q M ∧
        ∃ P J i j t,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
              Q P J ∧
            P e i ∧
              J j e ∧
                Q i t ∧
                  ¬Q j t ∧
                    ∀ (A B : X → X → Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
                          Q A B →
                        have T := fun x y => ∃ z, B z x ∧ P z y;
                        ∃ u v t,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                              T A e u ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                                A T e v ∧
                              Q u t ∧ Q v t
~~~

### ex_shift

~~~lean
fun {X} Q e o M =>
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M ∧
    M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q y t
~~~

### pmv_keep

~~~lean
fun {X} Q e o D =>
  ∀ (a : X),
    Concise.NativeIncidencePlane.Radial Q e a →
      a = o ∨
        ∃ H J,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
              Q H J ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_overlap
                Q D H ∧
              ∀ (z : X),
                (∀ (t w : X),
                    Q e t →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                          J J t w →
                        Q z w) →
                  z = a
~~~

### pmv_pair

~~~lean
fun {X} Q H J =>
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
      Q H ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
        Q J ∧
      ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v
~~~

### pmv_turn

~~~lean
fun {X} Q D x y =>
  D x y ∧
    (∀ (a : X), ∃ b, D b a) ∧
      (∀ {a b c d : X}, D a c → D b d → Q a b → Q c d) ∧
        ∃ B,
          B y x ∧
            (∀ (a : X), ∃ b, B a b) ∧
              (∀ {a b c d : X}, B a c → B b d → Q a b → Q c d) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
                  Q
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
                    D B)
~~~

### rg_recur

~~~lean
fun {X} Q M => ∀ (x : X), M x x → ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ Q w k ∧ ¬Q x k
~~~

### sx_quiet

~~~lean
fun {X} Q e x => ∀ (t : X), Concise.NativeIncidencePlane.Radial Q e t → ¬Q x t
~~~


## Scope of the paired recordings

Each checked proof occurs in exactly one row here. This groups proofs by use. It does not remove the hypotheses of any signature.

| Where used | Proofs |
|---|---:|
| Recovery theorem | 5,785 |
| Other abstract roots | 464 |
| Additional checks and examples | 2,105 |

[All recorded statements](paired-inventory.md) includes the exact name and original type of every proof.
