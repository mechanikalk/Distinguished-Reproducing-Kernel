import OPSilentBlock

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

/-- Join equal blocks along the two intervals. Each new block starts
    at a multiple of d because its length is itself a multiple of d. -/
theorem op_silent_repeat (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dk : am_mul Q e o d k m) (hk : rc_count Q e o k)
    (hz : rc_count Q e o z) (ha : rc_count Q e o a) (hh : rc_count Q e o h)
    (step : ∀ b c u v x, rc_count Q e o b → CountDvd Q e o d b →
      IntrinsicSum Q b z c → OPTrail Q e o b m u → OPTrail Q e o c m v →
      am_mul Q e o u v x → OPSilentPortion Q e o a h x)
    (hi : rc_count Q e o i) (mi : am_mul Q e o m i n)
    (ai : rpow_at Q e o a i r) (hi' : rpow_at Q e o h i s) :
    ∃ u v x, OPTrail Q e o o n u ∧ OPTrail Q e o z n v ∧
      am_mul Q e o u v x ∧ OPSilentPortion Q e o r s x := by
  have hm := count_mul w hd hk dk
  refine rc_induct hi (fun j => ∀ l p q, am_mul Q e o m j l →
    rpow_at Q e o a j p → rpow_at Q e o h j q →
    ∃ u v x, OPTrail Q e o o l u ∧ OPTrail Q e o z l v ∧
      am_mul Q e o u v x ∧ OPSilentPortion Q e o p q x) ?_ ?_ n r s mi ai hi'
  · intro j jo l p q mj aj hj
    have lo := (am_zero w mj).mpr (.inr jo)
    obtain ⟨u,left⟩ := op_trail_exists w (rc_null am_refl) (rc_null lo)
    obtain ⟨v,right⟩ := op_trail_exists w hz (rc_null lo)
    obtain ⟨x,_,uv⟩ := cd_mul w left.2.1 right.2.1
    have xe := am_congr w uv am_one_left (op_trail_zero w left lo) (op_trail_zero w right lo)
    exact ⟨u,v,x,left,right,uv,op_portion_unit w
      (rpow_congr w aj (rpow_zero (cd_axis w ha)) am_refl jo)
      (rpow_congr w hj (rpow_zero (cd_axis w hh)) am_refl jo) xe⟩
  intro i j hi ih ij l p q mj aj hj
  obtain ⟨b,hb,mb⟩ := cd_mul w hm hi
  obtain ⟨r,_,ar,_⟩ := rpow_total w (cd_axis w ha) hi
  obtain ⟨s,_,hs,_⟩ := rpow_total w (cd_axis w hh) hi
  obtain ⟨u,v,x,left,right,uv,old⟩ := ih b r s mb ar hs
  have db : CountDvd Q e o d b :=
    cd_trans w (show CountDvd Q e o d m from ⟨k,hk,dk⟩) ⟨i,hi,mb⟩
  obtain ⟨c,bz⟩ := (an_group w).reversible.toProbeSum.total b z
  obtain ⟨g,first⟩ := op_trail_exists w hb hm
  obtain ⟨t,second⟩ := op_trail_exists w (count_add w hb hz bz) hm
  obtain ⟨y,hy,gt⟩ := cd_mul w first.2.1 second.2.1
  have block := step b c g t y hb db bz first second gt
  obtain ⟨u',hu,ug⟩ := cd_mul w left.2.1 first.2.1
  obtain ⟨v',hv,vt⟩ := cd_mul w right.2.1 second.2.1
  obtain ⟨x',_,prod⟩ := cd_mul w hu hv
  have bm := ag_distrib w ij mb (am_one_right w (cd_axis w hm)) mj
  have ob : IntrinsicSum Q o b b := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  exact ⟨u',v',x',op_trail_join w left ob first bm ug,
    op_trail_join w right (an_swap w bz) second bm vt,prod,
    op_portion_mul w block old ((rpow_step w ar ij).mp aj) ((rpow_step w hs ij).mp hj)
      (aq_comm w (aq_quad w ug vt uv gt prod) (cd_axis w hy))⟩

#print axioms op_silent_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
