import BKInterpolate
import BKSum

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Unit input, one multiple in range. The contribution to the total
    is a unit for the hit and another unit at each remaining step. -/
theorem bk_single (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hz : rc_count Q e o z) (zm : Smaller Q e o z m)
    (mz : IntrinsicSum Q m z n) (atN : BKAt Q e o F n m v) : IntrinsicSum Q z e v := by
  have hn := count_add w hm hz mz
  have one : CountDivision Q e o m n e z :=
    ⟨count_one w,hz,zm,m,am_one_right w (cd_axis w hm),mz⟩
  obtain ⟨i,q,r,s,t,A,B,a,b,u,_,iq,div,re,_,_,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w data hm nm hn atN
  obtain ⟨qe,rz⟩ := residue_unique w hm div one
  have first := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have io := rc_injective w (iq.resolve_left (fun bad =>
    am_one_live w (am_trans (am_rev qe) bad.2))) first qe
  have ao := (am_zero w sa).mpr (.inr (bk_empty w io old))
  have hit := cd_zero w (count_one w) (show SameRow Q o o from am_refl)
  have once : BOScan Q e o F o e e :=
    bo_next (rc_null am_refl) (bo_start am_refl am_refl) first (.inl ⟨hit,e,unit,first⟩)
  have twice : BOTotal Q e o F e e :=
    bo_next (rc_null am_refl) (bo_start am_refl am_refl) first (.inl ⟨hit,e,once,first⟩)
  have be := (bo_sum_data w (bo_sum_data w data)).2.2 q e B e div.1
    (fun qo => am_one_live w (am_trans (am_rev qe) qo)) qe cur twice
  have bt := am_congr w tb (am_one_right w (ad_axis w tb)) am_refl be
  have bv := (rc_add_zero w ao).mp (an_swap w ab)
  exact (ag_rows w rz am_refl (am_trans (am_rev bt) bv)).mp re

#print axioms bk_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
