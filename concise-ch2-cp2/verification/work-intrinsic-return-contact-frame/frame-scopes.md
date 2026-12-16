# Dependency scopes

Counts overlap. Each row is recomputed by following the direct dependencies of the indicated roots in the [saved graph](frame-audit.json.gz). The concrete example roots are excluded from the abstract closure.

| Roots | Declarations | Proofs |
|---|---:|---:|
| cf_datum cf_seed | 38 | 0 |
| uc_datum | 35 | 0 |
| cf_datum | 34 | 0 |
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
| uc_uniform | 1,114 | 856 |
| uc_skew_iff | 794 | 609 |
| All abstract roots | 7,757 | 6,027 |
| rf_solution alone | 52 | 0 |
| cf_inhabited including its model | 10,131 | 7,814 |
| cf_global cf_one_solution including their witness | 10,134 | 7,817 |

## What enters the solution rule

The 52 declarations used to express `rf_solution` are listed here. The checker also verifies that both input predicates exclude the cubic definitions, recovered chart, natural numbers, Booleans and temperature response.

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
| Ne | Init.Core | definition |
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
| Bridge | NativeProfileBridge | inductive |
| Bridge.mk | NativeProfileBridge | constructor |
| Parallel | NativeGenerationShiftCore | inductive |
| Aligned | NativePencilOrbitBase | definition |
| Parallel.mk | NativeGenerationShiftCore | constructor |
| Chain | NativeStateSymmetryGroup | definition |
| LineMotion | NativeTotalPairs | definition |
| cf_datum | ReturnFrameDatum | definition |
| cf_frame | ReturnFrameDatum | definition |
| co_overlap | ReturnCoTest | definition |
| co_trials | ReturnCoTest | definition |
| ex_shift | ReturnExcProjection | definition |
| ge_walk | ReturnGeoWalk | definition |
| sc_pair | SymmetryCorePair | definition |
| sx_next | SymmetryTrackLayer | definition |
| sx_quiet | SymmetryTrackHidden | definition |

## The two structures in the input

### Bridge

~~~lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop},
  (∀ (x : X), ∃ y, G x y) →
    (∀ (y : Y), ∃ x, G x y) →
      (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G
~~~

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


## Project definitions in the datum and the intermediate geometry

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

### cf_datum

~~~lean
fun {X} Q =>
  (∀ (H J : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q H H →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
            Q J J →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_overlap
            Q H J) ∧
    ∃ e o M,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.cf_frame
        Q e o M
~~~

### cf_frame

~~~lean
fun {X} Q e o M =>
  (∀ (x y : X), Q x y → Q y x) ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ex_shift
        Q e o M ∧
      (∀ (x y : X),
          M x y →
            Q x e →
              (∃ a D,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                    D x a ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a ∧ a ≠ o) ∧
                ∃ b T,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q T ∧
                    T y b ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e b) ∧
        ∃ f D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q e f ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D f e ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_trials
                    Q e o D ∧
                  ∃ u v t, M f u ∧ M u v ∧ Concise.NativeIncidencePlane.Radial Q f t ∧ Q f t ∧ Q v t
~~~

### cf_seed

~~~lean
fun {X} Q e o M =>
  (∀ (x y : X), Q x y → Q y x) ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ex_shift
        Q e o M ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ct_axis
          Q e o ∧
        (∀ (x : X),
            ∃ y D,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) ∧
          ∃ f,
            ¬Concise.NativeIncidencePlane.Origin Q f ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                Q e f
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

### co_trials

~~~lean
fun {X} Q e o D =>
  ∀ (a : X),
    Concise.NativeIncidencePlane.Radial Q e a →
      a = o ∨
        ∃ H J S k,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
              Q H J ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ge_walk
                Q e H S a ∧
              S a ∧
                Q a k ∧
                  (∀ (z : X), S z → Q z k → z = a) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_overlap
                      Q D H
~~~

### ex_shift

~~~lean
fun {X} Q e o M =>
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M ∧
    M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Concise.NativeIncidencePlane.Radial Q e t ∧ Q y t
~~~

### ge_walk

~~~lean
fun {X} Q e M S a =>
  ∀ (P : (X → Prop) → X → Prop),
    (∀ (x : X),
        M e x →
          P
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
              Q e)
            x) →
      (∀ (A : X → Prop) (x y : X),
          P A x →
            M x y →
              P
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_next
                  Q A)
                y) →
        P S a
~~~

### sc_pair

~~~lean
fun {X} Q M N =>
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
      Q M ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
        Q N ∧
      ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u v)
~~~

### sx_next

~~~lean
fun {X} Q S z =>
  ∃ y,
    ¬Concise.NativeIncidencePlane.Origin Q y ∧
      S y ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q y z
~~~

### sx_quiet

~~~lean
fun {X} Q e x => ∀ (t : X), Concise.NativeIncidencePlane.Radial Q e t → ¬Q x t
~~~


## Scope of the paired recordings

Each checked proof occurs in exactly one row here. This groups proofs by use. It does not remove the hypotheses of any signature.

| Where used | Proofs |
|---|---:|
| Recovery theorem | 5,601 |
| Other abstract roots | 426 |
| Additional checks and examples | 2,097 |

[All recorded statements](paired-inventory.md) includes the exact name and original type of every proof.
