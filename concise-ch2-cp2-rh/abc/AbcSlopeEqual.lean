import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k m n r s u v : X}

/-- Each summand is coprime to its own sum. When the cross products
    agree, each sum divides the other, fixing all three rows. -/
theorem abc_slope_equal (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o i j k m s)
    (ak : am_mul Q e o a k u) (ic : am_mul Q e o i c v) (uv : SameRow Q u v) :
    SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k := by
  obtain ⟨hc,nc,_⟩ := abc_positive w left
  obtain ⟨ha,hb,na,_,ab,sum,_⟩ := left
  obtain ⟨hi,hj,ni,_,ij,add,_⟩ := right
  have hk := count_add w hi hj add
  have cop := (abc_support_coprime w ha hb sum ab).1
  have other := (abc_support_coprime w hi hj add ij).1
  have ka := aq_comm w ak (cd_axis w hk)
  have ci := aq_comm w ic (cd_axis w hc)
  obtain ⟨x,_,ac⟩ := cd_mul w ha hc
  obtain ⟨y,_,ik⟩ := cd_mul w hi hk
  have ck := abc_dvd_cancel w na ac ak (crt_product_dvd w ha hc ac cop
    ⟨k,hk,ak⟩ ⟨i,hi,am_move w ci am_refl am_refl (am_rev uv)⟩) hc
  have kc := abc_dvd_cancel w ni ik ic (crt_product_dvd w hi hk ik other
    ⟨c,hc,ic⟩ ⟨a,ha,am_move w ka am_refl am_refl uv⟩) hk
  have same := cd_antisymm w ck kc
  have ai := (am_cancel w nc (am_move w ka (am_rev same) am_refl am_refl) ci).mpr uv
  exact ⟨ai,(an_group w).cancel ((ag_rows w ai am_refl am_refl).mp sum) add same,same⟩

#print axioms abc_slope_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
