import OPDualLandau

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

/-- The product of the n successive positive rows after b.
    Its defining comparison retains both factorial readings. -/
def OPTrail (Q : X → X → Prop) (e o b n u : X) : Prop :=
  rc_count Q e o n ∧ rc_count Q e o u ∧
    ∃ s t l, OPFact Q e o b s ∧ IntrinsicSum Q b n l ∧
      OPFact Q e o l t ∧ am_mul Q e o s u t

theorem op_trail_exists (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hn : rc_count Q e o n) : ∃ u, OPTrail Q e o b n u := by
  obtain ⟨l,bn⟩ := (an_group w).reversible.toProbeSum.total b n
  obtain ⟨s,start⟩ := op_fact_exists w hb
  obtain ⟨a,fact⟩ := op_fact_exists w hn
  obtain ⟨t,stop⟩ := op_fact_exists w (count_add w hb hn bn)
  have ha := (op_row_counts w fact).2
  obtain ⟨x,_,sa⟩ := cd_mul w (op_row_counts w start).2 ha
  obtain ⟨v,hv,xv⟩ := op_fact_dvd w start fact bn stop sa
  obtain ⟨u,hu,av⟩ := cd_mul w ha hv
  exact ⟨u,hn,hu,s,t,l,start,bn,stop,op_reassociate w sa av xv⟩

theorem op_trail_zero (w : rw_marked Q e o f M D P)
    (trail : OPTrail Q e o b n u) (no : SameRow Q n o) : SameRow Q u e := by
  obtain ⟨_,_,s,t,l,start,bn,stop,su⟩ := trail
  have st := op_fact_unique w start stop ((rc_add_zero w no).mp bn)
  exact (am_cancel w (op_band_all w start).1 su
    (am_one_right w (cd_axis w (op_row_counts w start).2))).mpr (am_rev st)

theorem op_trail_dvd (w : rw_marked Q e o f M D P)
    (trail : OPTrail Q e o b n u) (fact : OPFact Q e o n a) : CountDvd Q e o a u := by
  obtain ⟨_,_,s,t,l,start,bn,stop,su⟩ := trail
  have ha := (op_row_counts w fact).2
  obtain ⟨x,_,sa⟩ := cd_mul w (op_row_counts w start).2 ha
  exact op_unscale w (op_band_all w start).1 ha sa su (op_fact_dvd w start fact bn stop sa)

theorem op_trail_unique (w : rw_marked Q e o f M D P)
    (left : OPTrail Q e o b n u) (right : OPTrail Q e o b n v) : SameRow Q u v := by
  obtain ⟨_,_,s,t,l,start,bn,stop,su⟩ := left
  obtain ⟨_,_,x,y,k,first,bn',last,xv⟩ := right
  have xs := op_fact_unique w first start am_refl
  have ty := op_fact_unique w stop last ((an_group w).single bn bn')
  exact (am_cancel w (op_band_all w start).1 su (am_move w xv xs am_refl am_refl)).mpr ty

#print axioms OPTrail
#print axioms op_trail_exists
#print axioms op_trail_zero
#print axioms op_trail_dvd
#print axioms op_trail_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
