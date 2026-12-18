import RHPolarTurn
import RHFirstResponse
import RHNodes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- First coefficient of (C + t V)(rho + t z) = S + t W modulo t².
    Neither the signed diagonal nor an assumed velocity occurs here. -/
def PolarSlope (Q : X → X → Prop) (e o c r v u z : X) :=
  ∃ a b, am_mul Q e o c z a ∧ am_mul Q e o r v b ∧ IntrinsicSum Q a b u

/-- Unit swept area forces C² z = 1, hence z = D. -/
theorem polar_speed (w : rw_marked Q e o f M D P)
    (cc : am_mul Q e o c c m) (md : am_mul Q e o m d e)
    (ar : Aligned Q e r) (cr : am_mul Q e o c r s) (jet : PolarTangent Q e o c s t v u) :
    PolarSlope Q e o c r v u z ↔ SameRow Q z d := by
  obtain ⟨_,b,l,_,_,cu,sv,el⟩ := jet
  have rc := ad_axis w cc
  have nm := fun h => am_one_live w ((am_zero w md).mpr (.inl h))
  have nc := fun h => nm ((am_zero w cc).mpr (.inl h))
  constructor
  · rintro ⟨a,i,cz,rv,ai⟩
    obtain ⟨j,ca,_⟩ := am_total w rc a
    have jl := ag_distrib w ai ca (contact_path w cr rv sv) cu
    exact (am_cancel w nm (am_compose w cc cz ca) md).mpr
      ((an_group w).cancel (an_swap w jl) (an_swap w el) am_refl)
  intro zd
  obtain ⟨a,cz,_⟩ := am_total w rc z
  obtain ⟨i,rv,_⟩ := am_total w ar v
  obtain ⟨p,ai⟩ := (an_group w).reversible.toProbeSum.total a i
  obtain ⟨j,cp,_⟩ := am_total w rc p
  have ca := contact_path w cc cz (am_move w md am_refl (am_rev zd) am_refl)
  have el' := ag_distrib w ai ca (contact_path w cr rv sv) cp
  have jb := (an_group w).single el' el
  exact ⟨a,i,cz,rv,(ag_rows w am_refl am_refl ((am_cancel w nc cp cu).mpr jb)).mp ai⟩

/-- Doubling the geodesic coordinate halves its speed. The half is
    found on the same recovered axis, even when the value is zero. -/
theorem polar_half (w : rw_marked Q e o f M D P) (rx : Aligned Q e x) :
    ∃ y, Aligned Q e y ∧ IntrinsicSum Q y y x ∧
      ∀ z, IntrinsicSum Q z z x → SameRow Q z y := by
  obtain ⟨i,ri,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨y,yi⟩ := ap_divide w ri rx (ri_two_live w two)
  have yy := (ri_double w two).mp (aq_comm w yi ri)
  exact ⟨y,ad_axis w yi,yy,fun _ zz => ri_half_unique w zz yy am_refl⟩

#print axioms PolarSlope
#print axioms polar_speed
#print axioms polar_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
