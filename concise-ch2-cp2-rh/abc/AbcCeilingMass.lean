import AbcMassLaws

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

variable {Y : X}

/-- Use a ceiling for the comparison as well as for the height.
    The sum and its radical are still observed together. -/
def AbcCeilingMass (Q : X → X → Prop) (e o k Y a b j : X) : Prop :=
  rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∃ c n r x y z, AbcPoint Q e o a b c n r ∧
    Within Q e o c Y ∧ rpow_at Q e o Y k x ∧ rpow_at Q e o r k y ∧
    am_mul Q e o j y z ∧ Smaller Q e o z x

def AbcCeilingLight (Q : X → X → Prop) (e o m v k Y a b j : X) : Prop :=
  AbcCeilingMass Q e o k Y a b j ∧
    ∃ x y, rpow_at Q e o j m x ∧ rpow_at Q e o Y v y ∧ Within Q e o x y

theorem abc_mass_ceiling (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (hit : AbcMass Q e o k Y a b j) :
    AbcCeilingMass Q e o k Y a b j := by
  obtain ⟨hj,nj,c,n,r,x,y,z,point,cY,ck,rk,jy,zx⟩ := hit
  obtain ⟨U,_,YU,_⟩ := rpow_total w (cd_axis w hY) (rpow_count ck)
  have xu := abc_power_mono w (abc_positive w point).1 hY cY ck YU
  have hz := count_mul w hj (abc_power_count w (abc_positive w point).2.2.2.2.1 rk) jy
  exact ⟨hj,nj,c,n,r,U,y,z,point,cY,YU,rk,jy,(abc_order w (abc_power_count w hY YU) hz).resolve_left
    fun uz => read_no_back w zx (within_trans w xu uz)⟩

theorem abc_ceiling_light (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (hit : AbcLight Q e o m v k Y a b j) :
    AbcCeilingLight Q e o m v k Y a b j :=
  ⟨abc_mass_ceiling w hY hit.1,hit.2⟩

theorem abc_ceiling_label (w : rw_marked Q e o f M D P) {B H A : X}
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) (nh : ¬ SameRow Q h o)
    (bh : rpow_at Q e o B h H) (bv : rpow_at Q e o B v A)
    (hY : rc_count Q e o Y) (yH : Within Q e o Y H)
    (hit : AbcCeilingLight Q e o h v k Y a b j) : Within Q e o j A := by
  obtain ⟨⟨hj,nj,_⟩,u,t,ju,yt,ut⟩ := hit
  have hH := abc_power_count w hB bh
  have hA := abc_power_count w hB bv
  obtain ⟨p,_,Hp,_⟩ := rpow_total w (cd_axis w hH) (rpow_count bv)
  obtain ⟨q,_,Aq,_⟩ := rpow_total w (cd_axis w hA) (rpow_count bh)
  have pq := abc_swap_indices w (rpow_count bh) (rpow_count bv) bh bv Hp Aq
  have Ap := rpow_move w Aq am_refl am_refl (am_rev pq)
  exact (abc_order w hj hA).resolve_right fun aj =>
    read_no_back w (abc_power_strict w hA (abc_power_live w hB nB bv) hj nj aj nh Ap ju)
      (within_trans w ut (abc_power_mono w hY hH yH yt Hp))

#print axioms AbcCeilingMass
#print axioms AbcCeilingLight
#print axioms abc_mass_ceiling
#print axioms abc_ceiling_light
#print axioms abc_ceiling_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
