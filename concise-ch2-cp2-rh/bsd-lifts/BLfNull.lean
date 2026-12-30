import BSimReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p a x : X}

/-- Square the signed clearing denominator to obtain a count.
    The prime misses its square, and the cleared value stays a
    whole multiple of the same prime. -/
theorem blf_null (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hit : BPoMultiple Q e o p p x) :
    BVNull Q e o p x := by
  obtain ⟨u,⟨d,b,hd,od,du,hb⟩,pu⟩ := hit
  obtain ⟨l,dd,_⟩ := am_total w (ad_axis w du) d
  obtain ⟨v,db,_⟩ := am_total w (ad_axis w du) b
  have hl := whole_square w hd dd
  obtain ⟨k,lx,_⟩ := am_total w (cd_axis w hl) x
  exact ⟨l,v,k,hl,fun div => bp_odd_product w hp hd hd od od dd (bhc_signed div),
    whole_mul w hd hb db,lx,packet_commute w (am_compose w dd du db) pu lx⟩

/-- A count representative and the cleared difference supply a
    clearing of the original row away from the observed prime. -/
theorem blf_clear (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (hit : BVAt Q e o p x a) :
    BPoClear Q e o p x := by
  obtain ⟨z,az,d,b,k,hd,pd,hb,dz,pb⟩ := hit
  have cz : BPoClear Q e o p z :=
    ⟨d,k,.inl hd,fun ev => pd (bp_even_count w hp hd ev),dz,whole_mul w (.inl hp.1) hb pb⟩
  exact bpo_add w hp (bpo_whole w hp (.inl ha)) cz az

#print axioms blf_null
#print axioms blf_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
