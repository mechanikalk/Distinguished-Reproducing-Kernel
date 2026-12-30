import AbcRaisedData
import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g m n p q r s t u v x y z A B R V : X}

/-- Cancelling the repeated part B in z = cq = (C u) B = Z B
    gives Z = C u for the two output radicals. Each prime of q
    occurs once in Z. Its occurrence lies in C exactly when it divides c. -/
theorem abc_lift_new (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V)
    (hp : CountPrime Q e o p) :
    (CountDvd Q e o p u ↔ CountDvd Q e o p q ∧ ¬ CountDvd Q e o p c) ∧
      (CountDvd Q e o p u → CountMultiplicity Q e o p u e) := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨_,_,raised,hq,nq,cq,_,hu,_,hg,ug,_,left,right,Ag,_⟩ := data
  obtain ⟨hz,nz,_⟩ := abc_positive w raised
  obtain ⟨_,C,cC,CA⟩ := left
  obtain ⟨hB,Z,zZ,ZB⟩ := right
  obtain ⟨L,_,Cu⟩ := cd_mul w cC.1 hu
  have LB := aq_quad w CA ug Cu Ag cq
  have nB : ¬ SameRow Q B o := fun bo => nz ((am_zero w ZB).mpr (.inr bo))
  have LZ := (am_cancel w nB (aq_comm w LB (cd_axis w hB))
    (aq_comm w ZB (cd_axis w hB))).mpr am_refl
  have CU := am_move w Cu am_refl am_refl LZ
  have nu : ¬ SameRow Q u o := fun uo => nq ((am_zero w ug).mpr (.inl uo))
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hu nu
  have support := multiplicity_support w hp tj
  have old := ((abc_radical_iff w hc nc).mp cC).2.2 p hp
  have singleZ (pq : CountDvd Q e o p q) : CountMultiplicity Q e o p Z e :=
    (((abc_radical_iff w hz nz).mp zZ).2.2 p hp).1
      (cd_trans w pq ⟨c,hc,aq_comm w cq (cd_axis w hq)⟩)
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have forward (pu : CountDvd Q e o p u) :
      CountDvd Q e o p q ∧ ¬ CountDvd Q e o p c := by
    have pq := cd_trans w pu (show CountDvd Q e o u q from ⟨g,hg,ug⟩)
    refine ⟨pq,?_⟩
    intro pc
    obtain ⟨l,ej⟩ := group.reversible.toProbeSum.total e j
    have le := tally_unique w (hit_weight w p) (tally_product w (old.1 pc) tj CU ej) (singleZ pq)
    have jo := group.cancel ((ag_rows w am_refl am_refl le).mp ej) (zero e).2 am_refl
    exact support.mp pu jo
  have fresh (pq : CountDvd Q e o p q) (miss : ¬ CountDvd Q e o p c) :
      CountMultiplicity Q e o p u e := by
    have je := tally_unique w (hit_weight w p)
      (tally_product w (old.2 miss) tj CU (zero j).1) (singleZ pq)
    exact tally_move w tj am_refl je
  refine ⟨⟨forward,?_⟩,fun pu => fresh (forward pu).1 (forward pu).2⟩
  rintro ⟨pq,miss⟩
  exact (multiplicity_support w hp (fresh pq miss)).mpr (am_one_live w)

#print axioms abc_lift_new
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
