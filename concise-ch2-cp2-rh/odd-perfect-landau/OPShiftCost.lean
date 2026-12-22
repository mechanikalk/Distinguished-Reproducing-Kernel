import OPShiftSum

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


/-- At index j a center k contributes the distance, with the
    cover Y in place of distance zero. -/
def OPShiftWeight (Q : X → X → Prop) (o k Y j a : X) : Prop :=
  (SameRow Q k j ∧ SameRow Q a Y) ∨
    ((¬ SameRow Q a o) ∧ (IntrinsicSum Q k a j ∨ IntrinsicSum Q j a k))

/-- z = k!. Before the center the unused factorial is kept on
    the left. From the center onward include the single cover. -/
def OPShiftCost (Q : X → X → Prop) (e o k z Y i c : X) : Prop :=
  rc_count Q e o c ∧
    ((∃ r t R, IntrinsicSum Q i r t ∧ IntrinsicSum Q t e k ∧
      OPFact Q e o r R ∧ am_mul Q e o c R z) ∨
    ∃ r T W, IntrinsicSum Q k r i ∧ OPFact Q e o r T ∧
      am_mul Q e o z Y W ∧ am_mul Q e o W T c)

/-- The extra factor k for a positive center aligns the product
    with k!. A zero center contributes the cover initially. -/
theorem op_shift_start {Y : X} (w : rw_marked Q e o f M D P)
    (fact : OPFact Q e o k z) (hY : rc_count Q e o Y) (io : SameRow Q i o) :
    ∃ c, OPShiftCost Q e o k z Y i c := by
  obtain ⟨hk,hz⟩ := op_row_counts w fact
  rcases rc_cases hk with ko|⟨r,hr,re⟩
  · obtain ⟨W,hW,zy⟩ := cd_mul w hz hY
    obtain ⟨c,hc,wz⟩ := cd_mul w hW hz
    refine ⟨c,hc,.inr ⟨k,z,W,?_,fact,zy,wz⟩⟩
    exact (rc_add_zero w ko).mpr (am_trans ko (am_rev io))
  obtain ⟨R,fr,kr⟩ := op_fact_strip w hr re fact
  exact ⟨k,hk,.inl ⟨r,r,R,an_swap w ((rc_add_zero w io).mpr am_refl),re,fr,kr⟩⟩

theorem op_shift_end {Y : X} (w : rw_marked Q e o f M D P)
    (fact : OPFact Q e o k z) (hY : rc_count Q e o Y) (km : Within Q e o k m)
    (cost : OPShiftCost Q e o k z Y m c) (fm : OPFact Q e o m b)
    (by' : am_mul Q e o b Y t) : CountDvd Q e o c t := by
  rcases cost.2 with ⟨r,i,R,mr,ie,fr,_⟩|⟨r,T,W,kr,fr,zy,wt⟩
  · exact (read_no_back w (show Smaller Q e o i k from ⟨e,count_one w,am_one_live w,ie⟩)
      (within_trans w km ⟨r,(op_row_counts w fr).1,mr⟩)).elim
  have hT := (op_row_counts w fr).2
  obtain ⟨v,_,zt⟩ := cd_mul w (op_row_counts w fact).2 hT
  obtain ⟨u,_,yt⟩ := cd_mul w hY hT
  have zu := op_reassociate w zy yt wt
  exact op_pair_dvd w hY hY (op_fact_dvd w fact fr kr fm zt) (cd_self w hY)
    (am_compose w zt (aq_comm w yt (cd_axis w hT)) zu) by'

#print axioms OPShiftWeight
#print axioms OPShiftCost
#print axioms op_shift_start
#print axioms op_shift_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
