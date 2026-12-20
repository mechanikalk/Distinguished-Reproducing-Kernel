import ThermalPooledMasses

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

/-- The first moment of two masses against two fixed endpoint readings. -/
def CutMoment (Q : X → X → Prop) (e o s t a b m : X) : Prop :=
  ∃ i j, am_mul Q e o s a i ∧ am_mul Q e o t b j ∧ IntrinsicSum Q i j m

/-- At a fixed total the moment is a translate of the second mass
    multiplied by the difference in the endpoint readings. -/
theorem thermal_moment_reduce (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b T) (sh : IntrinsicSum Q s h t)
    (st : am_mul Q e o s T C) (hb : am_mul Q e o h b B) :
    CutMoment Q e o s t a b m ↔ IntrinsicSum Q C B m := by
  obtain ⟨u,sb,_⟩ := am_total w (ad_axis w st) b
  constructor
  · rintro ⟨i,j,sa,tb,ij⟩
    have iu := ag_distrib w ab sa sb st
    have ub := ad_right w (an_group w) sh sb hb tb
    exact an_swap w (az_rotate w (an_swap w ub) (an_swap w iu) (an_swap w ij))
  intro cb
  obtain ⟨i,sa,_⟩ := am_total w (ad_axis w st) a
  obtain ⟨j,tb,_⟩ := am_total w (an_sum_axis w (ad_axis w st) (ad_axis w hb) sh) b
  exact ⟨i,j,sa,tb,az_rotate w (ag_distrib w ab sa sb st)
    (ad_right w (an_group w) sh sb hb tb) cb⟩

/-- The total and any one moment with strictly ordered readings
    recover both masses, with no positivity test on the competitors. -/
theorem thermal_moment_identifies (w : rw_marked Q e o f M D P)
    (ns : ro_real_square Q e o s) (lt : ro_less Q e o s t)
    (ab : IntrinsicSum Q a b T) (read : CutMoment Q e o s t a b m)
    (xy : IntrinsicSum Q x y T) :
    CutMoment Q e o s t x y m ↔ SameRow Q x a ∧ SameRow Q y b := by
  obtain ⟨h,ph,sh⟩ := lt
  obtain ⟨C,sc,_⟩ := am_total w (am_star_axis w (ro_self w ns)) T
  obtain ⟨B,hb,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) b
  obtain ⟨Y,hy,_⟩ := am_total w (ad_axis w hb) y
  have cb := (thermal_moment_reduce w ab sh sc hb).mp read
  constructor
  · intro test
    have cy := (thermal_moment_reduce w xy sh sc hy).mp test
    have yb := (am_cancel w ph.2 hy hb).mpr ((an_group w).cancel cy cb am_refl)
    exact ⟨(an_group w).cancel (an_swap w ((ag_rows w am_refl yb am_refl).mp xy))
      (an_swap w ab) am_refl,yb⟩
  rintro ⟨_,yb⟩
  exact (thermal_moment_reduce w xy sh sc (am_move w hb am_refl (am_rev yb) am_refl)).mpr cb

#print axioms CutMoment
#print axioms thermal_moment_reduce
#print axioms thermal_moment_identifies
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
