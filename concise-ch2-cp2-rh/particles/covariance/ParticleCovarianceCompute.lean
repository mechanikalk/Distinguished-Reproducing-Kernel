import ParticleCovarianceShift
import ParticleCovarianceFormula

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b i j k r t Z : X}
variable {F' G' H' I' J' R' S' : X → X → Prop}

/-- The transported area map gives RV = UR. Adding this to
    RU = US + Id and using R + S = Id gives R(U + V) = U + Id.
    Hence twice the motion is determined by the three area outputs. -/
theorem particle_covariance_compute (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (phaseGap : IntrinsicSum Q b Z a) (kr : TableAction K R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') (ih : SectionMove R' I' H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rk : Aligned Q e k) (jz : am_mul Q e o j Z e) :
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    read H' I' J' → read I' J' H' → read J' H' I' →
    (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) →
    (∀ x y z, AreaOutput Q e o f I' x y → AreaOutput Q e o f I' y z → IntrinsicSum Q x z o) →
    (∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a) →
    ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u → AreaOutput Q e o f I' x v →
      AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro read hit hi hj sqU sqV areaR
  have anti := particle_closure_symmetry w kc two three ph pi pj hit.2
  have shift := particle_covariance_shift w kc lp two three first second fr gr fs gs
    phaseGap kr ph fit ri rk jz
  refine particle_covariance_formula w kc lp kr hit.1 hi.1 hj.1 sqU sqV hit.2 anti ?_
  intro x u v p q y xu xv up vq pq
  obtain ⟨b,xb⟩ := kr.total x
  obtain ⟨c,xc⟩ := ks.total x
  obtain ⟨d,cd,_⟩ := particle_area_total w kc two three ph c
  have bq := particle_closure_move w kc lp kr ks inv areaR ih xb vq xv
  have qd := (hs_action_linear w kc lp hit.1).2.2.1 bq cd xu (back x b c xb xc)
  have dx := shift x c u d p xc xu cd up
  obtain ⟨l,ux⟩ := (an_group w).reversible.toProbeSum.total u x
  have yl := (an_group w).single (an_swap w pq) (az_rotate w qd dx ux)
  exact (ag_rows w am_refl am_refl (am_rev yl)).mp ux

#print axioms particle_covariance_compute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
