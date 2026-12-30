import ThermalModeRecord
import ThermalFactorTest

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

/-- The two measured rows are distinct. From N+2W=3x and
    N=x(1+q) we recover the exact positive gap 2x-2W=xq. -/
theorem thermal_factor_apart (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (px : ro_positive Q e o x) (pq : ro_positive Q e o q)
    (eq' : IntrinsicSum Q e q W) (prod : am_mul Q e o x W N)
    (rw : am_mul Q e o r W j) (nj : IntrinsicSum Q N j i) (sx : am_mul Q e o s x i) :
    ro_less Q e o W x := by
  obtain ⟨m,xq,_⟩ := am_total w (ad_axis w prod) q
  obtain ⟨d,rx,_⟩ := am_total w (ad_axis w rw) x
  have xm := ag_distrib w eq' (am_one_right w (ad_axis w prod)) xq prod
  have xd := ad_right w (an_group w) (an_swap w three) am_one_left rx sx
  have jm := az_difference w nj xd xm
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  exact (ro_dilate w pr rw rx).mpr ⟨m,ro_times w px pq xq,jm⟩

/-- Identify the relative shift by cancellation of the original count. -/
theorem thermal_factor_probe (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (av : am_mul Q e o a v c) (au : am_mul Q e o a u c)
    (fit : ShiftFit Q e o v E N R) : ShiftFit Q e o u E N R := by
  obtain ⟨p,q,t,vn,ep,vq,et⟩ := fit
  have vu := (am_cancel w na av au).mpr am_refl
  exact ⟨p,q,t,am_move w vn vu am_refl am_refl,ep,am_move w vq vu am_refl am_refl,et⟩

#print axioms thermal_factor_apart
#print axioms thermal_factor_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
