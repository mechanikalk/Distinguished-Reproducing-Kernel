# Dependency scopes

Counts overlap. Each row is recomputed by following the direct dependencies of the indicated roots in the [saved graph](meet-audit.json.gz). The three model examples are excluded from the abstract closure.

| Roots | Declarations | Proofs |
|---|---:|---:|
| mt_st_dir mt_st_rot mt_datum mt_process | 37 | 0 |
| mt_datum | 35 | 0 |
| mt_no_cover | 147 | 87 |
| mt_not_still | 149 | 87 |
| mt_origin mt_intersection | 208 | 139 |
| mt_gain mt_growth_iff | 1,049 | 800 |
| mt_equivalent mt_exact | 1,056 | 802 |
| mt_solution mt_equation | 7,027 | 5,454 |
| mt_tower | 7,040 | 5,464 |
| mt_record | 7,039 | 5,461 |
| mt_freeze | 6,612 | 5,119 |
| All abstract roots | 7,227 | 5,602 |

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
| Bridge | NativeProfileBridge | inductive |
| Bridge.mk | NativeProfileBridge | constructor |
| Parallel | NativeGenerationShiftCore | inductive |
| ProbeHit | NativeGenerationProbesCore | definition |
| Aligned | NativePencilOrbitBase | definition |
| Parallel.mk | NativeGenerationShiftCore | constructor |
| Chain | NativeStateSymmetryGroup | definition |
| LineMotion | NativeTotalPairs | definition |
| co_overlap | ReturnCoTest | definition |
| co_trials | ReturnCoTest | definition |
| co_turns | ReturnCoTest | definition |
| ex_shift | ReturnExcProjection | definition |
| ge_walk | ReturnGeoWalk | definition |
| mt_datum | ReturnMeetDatum | definition |
| mt_process | ReturnMeetDatum | definition |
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


## Project definitions used to form the datum and in the stationary case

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

### Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit

~~~lean
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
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

### co_turns

~~~lean
fun {X} Q e o =>
  (∀ (x : X),
      ∃ y D,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) ∧
    ∃ f D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
          Q e f ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
          D f e ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_trials
              Q e o D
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

### mt_datum

~~~lean
fun {X} Q =>
  (∀ (x y : X), Q x y → Q y x) ∧
    ∃ e o D M,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
          Q D D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mt_process
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M
~~~

### mt_process

~~~lean
fun {X} Q e o M =>
  (∀ (x y : X), Q x y → Q y x) ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ex_shift
        Q e o M ∧
      (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬M x x) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_turns
            Q e o ∧
          ∀ (D : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sc_pair
                Q D D →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_trials
                Q e o D
~~~

### mt_st_dir

~~~lean
fun {X} Q a b =>
  Q a a ∧
    ¬Q b a ∧
      ¬Q b b ∧
        (∃ t, Q b t) ∧
          (¬∃ t, Q a t ∧ Q b t) ∧
            (∀ (t : X),
                Concise.NativeIncidencePlane.Radial Q a t →
                  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t a ∨
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q t b) ∧
              ∀ (x : X),
                Q x a ∨
                  Q x b ∨
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                      Q a x
~~~

### mt_st_rot

~~~lean
fun {X} Q M =>
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M ∧
    ∀ (a b : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.mt_st_dir
          Q a b →
        (∀ (x y : X), M x y → Concise.NativeIncidencePlane.Same Q a x y) ∨
          (∀ (x y : X),
              M x y →
                (Q x a ↔ Q y b) ∧
                  (Q x b ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                        Q a y) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                        Q a x ↔
                      Q y a)) ∨
            ∀ (x y : X),
              M x y →
                (Q x a ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                      Q a y) ∧
                  (Q x b ↔ Q y a) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.sx_quiet
                        Q a x ↔
                      Q y b)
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
