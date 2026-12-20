import AbcSmoothTarget

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At most s ordered entries for all sufficiently large s. -/
def AbcSmoothLinear (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s, rc_count Q e o s → Smaller Q e o T s →
        AbcAtMost Q e o s (AbcSmoothEntry Q e o s k l)

theorem abc_smooth_linear (w : rw_marked Q e o f M D P)
    (target : AbcSmoothTarget Q e o) : AbcSmoothLinear Q e o := by
  intro k l hk nk kl
  obtain ⟨T,hT,nT,all⟩ := target k l hk nk kl
  refine ⟨T,hT,nT,?_⟩
  intro s hs Ts
  obtain ⟨V,z,hV,VV,⟨g,hg,_,zg⟩,cap⟩ := all s hs Ts
  have vs : Within Q e o V s := by
    rcases rc_cases hV with vo|⟨a,ha,ae⟩
    · exact ⟨s,hs,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩
    have nv := roc_live w ha ae
    exact within_trans w (divisor_within w hV (aq_live w VV nv nv) ⟨V,hV,VV⟩)
      ⟨g,hg,zg⟩
  exact fun n A hn hits sep => within_trans w (cap n A hn hits sep) vs

#print axioms AbcSmoothLinear
#print axioms abc_smooth_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
