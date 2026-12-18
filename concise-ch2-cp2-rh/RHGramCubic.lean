import RHCenteredCubic
import RHGramTriangle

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
variable {g h : X} {sign : Bool} {A B C : X × X}

/-- Evaluate the actual centered determinant in the outgoing normalization.
    For the uncentered packet use h = λ − 1. No square roots are required. -/
def GramCharacteristic (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) (h k : X) :=
  ∃ x u y z v t,
    OutgoingRatio Q e o (hs_form Q e o sign) A B x ∧
    OutgoingRatio Q e o (hs_form Q e o sign) A C u ∧
    OutgoingRatio Q e o (hs_form Q e o sign) B A y ∧
    OutgoingRatio Q e o (hs_form Q e o sign) B C z ∧
    OutgoingRatio Q e o (hs_form Q e o sign) C A v ∧
    OutgoingRatio Q e o (hs_form Q e o sign) C B t ∧
    CenteredDet Q e o x u y z v t h k

/-- Hold the three pair readings and h fixed. The only remaining
    distinction in the cubic value is the sum of the oriented products. -/
theorem rank_cubic_compare (w : rw_marked Q e o f M D P) {r' s' d' k' : X}
    (one : RankCubic Q e o a b c r s h d)
    (two : RankCubic Q e o a b c r' s' h d')
    (rk : IntrinsicSum Q r s k) (rk' : IntrinsicSum Q r' s' k') :
    SameRow Q d d' ↔ SameRow Q k k' := by
  obtain ⟨_,_,_,_,_,_,_,ab,cg,rs,hm,hh,hj,pd,pk⟩ := one
  obtain ⟨_,_,_,_,_,_,_,ab',cg',rs',hm',hh',hj',pd',pk'⟩ := two
  have group := an_group w
  have mm := group.single ((ag_rows w am_refl (group.single ab ab') am_refl).mp cg) cg'
  have pp := am_congr w hm hm' am_refl mm
  have ll := am_congr w hj hj' am_refl (am_congr w hh hh' am_refl am_refl)
  have left := (ag_rows w am_refl (group.single rs rk) am_refl).mp pk
  have right := (ag_rows w am_refl (group.single rs' rk') am_refl).mp pk'
  constructor
  · intro dd
    have eq := group.single ((ag_rows w pp dd am_refl).mp pd) pd'
    exact group.cancel ((ag_rows w eq am_refl am_refl).mp left) right ll
  intro eq
  have same := group.cancel ((ag_rows w eq am_refl am_refl).mp (an_swap w left)) (an_swap w right) ll
  exact group.cancel ((ag_rows w pp am_refl am_refl).mp pd) pd' same

theorem gram_characteristic_total (w : rw_marked Q e o f M D P)
    (tri : GramTriangle Q e o sign A B C a b c r d) (rh : Aligned Q e h) :
    ∃ k, GramCharacteristic Q e o sign A B C h k := by
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,_⟩ := tri.2.2.2.2
  have neg {x : X} (rx : Aligned Q e x) : ∃ y, IntrinsicSum Q x y o ∧ Aligned Q e y := by
    obtain ⟨y,xy,_⟩ := (an_group w).inverse x
    exact ⟨y,xy,az_diff_axis w rx (am_null w) xy⟩
  obtain ⟨x',xx,rx⟩ := neg (gram_entry_axis w ab)
  obtain ⟨u',uu,ru⟩ := neg (gram_entry_axis w ac)
  obtain ⟨y',yy,ry⟩ := neg (gram_entry_axis w ba)
  obtain ⟨z',zz,rz⟩ := neg (gram_entry_axis w bc)
  obtain ⟨v',vv,rv⟩ := neg (gram_entry_axis w ca)
  obtain ⟨t',tt,rt⟩ := neg (gram_entry_axis w cb)
  obtain ⟨k,vol⟩ := hp_det_total w (F:=(h,x',u')) (G:=(y',h,z')) (H:=(v',t',h))
    ⟨rh,rx,ru⟩ ⟨ry,rh,rz⟩ ⟨rv,rt,rh⟩
  exact ⟨k,x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,x',u',y',z',v',t',xx,uu,yy,zz,vv,tt,vol⟩

/-- Read all six entries from the determinant. The reverse cycle gives
    the conjugate of the forward one even when a comparison vanishes. -/
theorem gram_characteristic_value (w : rw_marked Q e o f M D P)
    (tri : GramTriangle Q e o sign A B C a b c r d) (rs : am_star Q e o r s)
    (read : GramCharacteristic Q e o sign A B C h k) :
    RankCubic Q e o a b c r s h k := by
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩ := read
  obtain ⟨first,second,third,loop,_⟩ := tri
  have xy := gram_pair_product w ab ba first
  have zt := gram_pair_product w bc cb second
  have vu := gram_pair_product w ca ac third
  obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r',iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  have eq := gram_loop_single w (x:=r') ⟨x,z,v,i,ab,bc,ca,xz,iv⟩ loop
  have ru := gram_entry_axis w ac
  have ry := gram_entry_axis w ba
  have rt := gram_entry_axis w cb
  obtain ⟨j,uy,_⟩ := am_total w ru y
  obtain ⟨s',jt,_⟩ := am_total w (am_closed w uy ry) t
  obtain ⟨l,ut,_⟩ := am_total w ru t
  obtain ⟨_,yk,_⟩ := am_total w ry l
  have sy := az_actions w (ap_star_add w) (aq_comm w uy ry) (aq_comm w jt rt) (aq_comm w ut rt) yk
  have ky := aq_comm w (am_move w yk am_refl am_refl (am_rev sy)) (am_closed w ut rt)
  have rev : GramLoop Q e o sign A C B s' := ⟨u,t,y,l,ac,cb,ba,ut,ky⟩
  have eq' := am_star_congr w (gram_loop_adjoint w loop rev) rs am_refl
  exact centered_cubic w det xy zt vu xz (am_move w iv am_refl am_refl eq) uy
    (am_move w jt am_refl am_refl eq')

theorem gram_characteristic (w : rw_marked Q e o f M D P)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (rs : am_star Q e o r s) (rh : Aligned Q e h) :
    GramCharacteristic Q e o sign A B C h k ↔ RankCubic Q e o a b c r s h k := by
  refine ⟨gram_characteristic_value w tri rs,?_⟩
  intro test
  obtain ⟨j,read⟩ := gram_characteristic_total w tri rh
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total r s
  have same := (rank_cubic_compare w (gram_characteristic_value w tri rs read)
    test sum sum).mpr am_refl
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,x',u',y',z',v',t',xx,uu,yy,zz,vv,tt,
    ha,hb,hc,T,wedge,dot⟩ := read
  exact ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,x',u',y',z',v',t',xx,uu,yy,zz,vv,tt,
    ha,hb,hc,T,wedge,hp_dot_move w dot same⟩

#print axioms GramCharacteristic
#print axioms rank_cubic_compare
#print axioms gram_characteristic_total
#print axioms gram_characteristic_value
#print axioms gram_characteristic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
