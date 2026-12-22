import OPSilentSize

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

/-- A divisor of u missed by all returns contains at least
    the two prior copies of a times h. -/
def OPSilentPortion (Q : X → X → Prop) (e o a h u : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o h ∧ rc_count Q e o u ∧
    ∃ g j l, am_mul Q e o a a g ∧ am_mul Q e o g h j ∧
      OPSilent Q e o l ∧ CountDvd Q e o l u ∧ Within Q e o j l

theorem op_portion_unit (w : rw_marked Q e o f M D P)
    (ae : SameRow Q a e) (he : SameRow Q h e) (ue : SameRow Q u e) :
    OPSilentPortion Q e o a h u := by
  have one := count_one w
  have ee : am_mul Q e o e e e := am_one_left
  exact ⟨count_move w one (am_rev ae),count_move w one (am_rev he),count_move w one (am_rev ue),
    e,e,e,am_move w ee (am_rev ae) (am_rev ae) am_refl,am_move w ee am_refl (am_rev he) am_refl,
    op_silent_unit w,cd_move w (cd_self w one) am_refl (am_rev ue),
    o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩

theorem op_portion_mul (w : rw_marked Q e o f M D P)
    (left : OPSilentPortion Q e o a h u) (right : OPSilentPortion Q e o b i v)
    (ab : am_mul Q e o a b c) (hi : am_mul Q e o h i j) (uv : am_mul Q e o u v x) :
    OPSilentPortion Q e o c j x := by
  obtain ⟨ha,hh,hu,r,s,t,aa,rh,ht,tu,st⟩ := left
  obtain ⟨hb,hk,hv,p,q,y,bb,pi,hy,yv,qy⟩ := right
  have hr := count_mul w ha ha aa
  have hp := count_mul w hb hb bb
  obtain ⟨k,_,rp⟩ := cd_mul w hr hp
  obtain ⟨l,_,sq⟩ := cd_mul w (count_mul w hr hh rh) (count_mul w hp hk pi)
  obtain ⟨m,_,ty⟩ := cd_mul w ht.1 hy.1
  exact ⟨count_mul w ha hb ab,count_mul w hh hk hi,count_mul w hu hv uv,
    k,l,m,aq_quad w aa bb ab ab rp,aq_quad w rh pi rp hi sq,op_silent_mul w ht hy ty,
    op_pair_dvd w hy.1 hv tu yv ty uv,op_mul_limits w ht.1 (count_mul w hp hk pi) st qy sq ty⟩

#print axioms OPSilentPortion
#print axioms op_portion_unit
#print axioms op_portion_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
