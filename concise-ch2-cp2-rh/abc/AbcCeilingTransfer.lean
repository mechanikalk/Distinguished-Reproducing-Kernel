import AbcCeilingMass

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

variable {Y C T U V : X}

/-- Compare all labels at the first exponent and an enlarged ceiling.
    The same C works for every ordered sum and every copy index. -/
theorem abc_ceiling_transfer (w : rw_marked Q e o f M D P)
    (nk : ¬ SameRow Q k o) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hC : rc_count Q e o C) (yk : rpow_at Q e o Y k T) (tC : Within Q e o T C)
    (tm : rpow_at Q e o T m U) (cu : rpow_at Q e o C u V) (uv : Within Q e o U V)
    (hit : AbcCeilingMass Q e o k Y a b j) : AbcCeilingLight Q e o m u e C a b j := by
  obtain ⟨hj,nj,c,n,r,x,y,z,point,cY,yx,ry,jy,g,hg,ng,zg⟩ := hit
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  have zT := (ag_rows w am_refl am_refl (rpow_unique w yx yk)).mp zg
  have lt : Smaller Q e o z T := ⟨g,hg,ng,zT⟩
  have cy := within_trans w (within_trans w cY (abc_radix_bound w nk hY nY yk)) tC
  have jz := divisor_within w hj (aq_live w jy nj (abc_power_live w hr nr ry))
    ⟨y,abc_power_count w hr ry,jy⟩
  obtain ⟨p,hp,jr⟩ := cd_mul w hj hr
  have pz := abc_mul_mono w hj (abc_power_count w hr ry)
    (abc_within_self w j) (abc_radix_bound w nk hr nr ry) jr jy
  have pC := (abc_order w hC hp).resolve_left fun Cp =>
    read_no_back w lt (within_trans w tC (within_trans w Cp pz))
  obtain ⟨J,jm,_⟩ := abc_power w hj nj (rpow_count tm)
  have jT := within_trans w jz (show Within Q e o z T from ⟨g,hg,zT⟩)
  exact ⟨⟨hj,nj,c,n,r,C,r,p,point,cy,rpow_one w (cd_axis w hC),
      rpow_one w (cd_axis w hr),jr,pC⟩,J,V,jm,cu,
      within_trans w (abc_power_mono w hj (abc_power_count w hY yk) jT jm tm) uv⟩

#print axioms abc_ceiling_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
