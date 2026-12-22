import OPCarryMatch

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

/-- Recover the carry equation on any representatives of the three orbit rows. -/
theorem op_carry_offset_rows (w : rw_marked Q e o f M D P) (hz : CountPrime Q e o z)
    (carry : OPOrbitCarry Q e o r z g t i d)
    (ie : IntrinsicSum Q i e j) (ig : IntrinsicSum Q i g k)
    (ta : OPOrbitRow Q e o r z t i a) (tp : OPOrbitRow Q e o r z t j p)
    (tq : OPOrbitRow Q e o r z t k q) :
    ∃ x y, IntrinsicSum Q a a x ∧ IntrinsicSum Q p q y ∧ OPCarry Q e o z x y d := by
  obtain ⟨j',k',a',p',q',x,y,ie',ig',ta',tp',tq',aa,pq,eq⟩ := carry
  have ra := op_orbit_single w hz ta ta' am_refl
  have rp := op_orbit_single w hz tp tp' ((an_group w).single ie ie')
  have rq := op_orbit_single w hz tq tq' ((an_group w).single ig ig')
  exact ⟨x,y,(ag_rows w ra ra am_refl).mpr aa,(ag_rows w rp rq am_refl).mpr pq,eq⟩

/-- Equal carries give the same displacement on both rows. Exchanging
    their second entries gives the same sum as doubling the first offset. -/
theorem op_carry_offset (w : rw_marked Q e o f M D P) (hz : CountPrime Q e o z)
    (left : OPOrbitCarry Q e o r z g t i d) (right : OPOrbitCarry Q e o r z g u i h)
    (same : SameRow Q d h) (ie : IntrinsicSum Q i e j) (ig : IntrinsicSum Q i g k)
    (first : OPOrbitOffset Q e o r z t u i x) (second : OPOrbitOffset Q e o r z t u j y)
    (last : OPOrbitOffset Q e o r z t u k v) :
    ∃ h, IntrinsicSum Q x x h ∧ IntrinsicSum Q y v h := by
  obtain ⟨_,a,a',ta,ua,ax⟩ := first
  obtain ⟨_,p,p',tp,up,py⟩ := second
  obtain ⟨_,q,q',tq,uq,qv⟩ := last
  obtain ⟨b,c,aa,pq,l,m,zd,bz,cl⟩ := op_carry_offset_rows w hz left ie ig ta tp tq
  obtain ⟨b',c',aa',pq',l',m',zh,bz',cl'⟩ := op_carry_offset_rows w hz right ie ig ua up uq
  have ll := am_congr w zd zh am_refl same
  have one : OPBalanceGrid Q z b c l := ⟨m,an_swap w cl,bz⟩
  have other : OPBalanceGrid Q z b' c' l :=
    ⟨m',an_swap w ((ag_rows w am_refl ll am_refl).mpr cl'),bz'⟩
  obtain ⟨_,eq,eq'⟩ := op_balance_grid_swap w one other
  exact op_balance_grid_lift w ax py qv aa aa' pq pq' eq (an_swap w eq')

#print axioms op_carry_offset_rows
#print axioms op_carry_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
