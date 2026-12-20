import ThermalLiftGrid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every positive recovered multiplier is realized by a measured
    partition. This supplies trial grids without assuming divisibility
    of arbitrary scalars or postulating a refinement process. -/
theorem thermal_window_realize (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (yu : IntrinsicSum Q y u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (gu : am_mul Q e o g u e)
    (ej : IntrinsicSum Q e j g) (nj : ro_real_square Q e o j)
    (ck : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ v z, IntrinsicSum Q v z e ∧ ro_positive Q e o z ∧ am_mul Q e o z k u ∧
      UnitPartition Q e o v (SpanGrid Q e o v) ∧
      (∀ a, SpanReach Q e o y a → SpanReach Q e o v a) ∧
      (ro_less Q e o e k → ro_less Q e o z u) := by
  obtain ⟨x,kg,_⟩ := am_total w (am_star_axis w (rc_self w ck)) g
  have cx := count_mul w ck cg kg
  obtain ⟨_,xx,_⟩ := am_total w (am_star_axis w (rc_self w cx)) x
  obtain ⟨_,_,v,z,_,_,_,vz,pz,xz,_,_,cover,_⟩ := thermal_lift_grid w kc lp ck nk nj ej kg cx xx
  have xu := am_compose w kg gu (am_one_right w (ad_axis w kg))
  have zk := thermal_reassociate w (am_reverse w xz) xu am_one_left
  refine ⟨v,z,vz,pz,zk,cover,?_,(ro_dilate w pz (am_one_right w (ad_axis w zk)) zk).mp⟩
  intro a reach
  obtain ⟨le,i,ci,ui⟩ := (thermal_span_rank w yu pu).mp reach
  obtain ⟨l,ki,_⟩ := am_total w (ad_axis w kg) i
  exact (thermal_span_rank w vz pz).mpr
    ⟨le,l,count_mul w ck ci ki,thermal_reassociate w zk ki ui⟩

#print axioms thermal_window_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
