import OPShiftSelect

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


/-- Preserving the offset modulo a divisor preserves the answer
    to its divisibility test on the norm. -/
theorem op_shift_pattern (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (ah : IntrinsicSum Q a h x) (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e n)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ih : CountDvd Q e o i h) :
    CountDvd Q e o i b ↔ CountDvd Q e o i n := by
  obtain ⟨j,hj,ij⟩ := ih
  have ax := residue_add_multiple w ha hi ni hj ij ah
  have bn := residue_add_right w hi ni (residue_mul w hi ni ax ax aa xx) (count_one w) ae ue
  exact ⟨residue_dvd_transport w hi bn,residue_dvd_transport w hi (residue_symm bn)⟩

/-- The old norm occurs in the smaller factor q whenever it
    divides the displacement and the prime mark is above x. -/
theorem op_shift_retained (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (nh : ¬ SameRow Q h o) (bh : CountDvd Q e o b h)
    (ah : IntrinsicSum Q a h x) (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e n)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (hq : rc_count Q e o q)
    (pq : am_mul Q e o p q n) : CountDvd Q e o b q := by
  have hs := count_mul w ha ha aa
  have hb := rc_succ hs ae
  have nb := roc_live w hs ae
  have bx := within_trans w (divisor_within w hb nh bh) ⟨a,ha,an_swap w ah⟩
  obtain ⟨i,hi,bi⟩ := (op_shift_pattern w ha aa ae ah xx ue hb nb bh).mp (cd_self w hb)
  obtain ⟨j,hj,pj⟩ := (count_euclid w hp hb hi bi ⟨q,hq,pq⟩).resolve_left
    (fun pb => read_no_back w xp (within_trans w (divisor_within w hp.1 nb pb) bx))
  obtain ⟨z,_,bj⟩ := cd_mul w hb hj
  have pz := op_reassociate w pj
    (aq_comm w bj (cd_axis w hj)) (aq_comm w bi (cd_axis w hi))
  exact ⟨j,hj,am_move w bj am_refl am_refl ((am_cancel w hp.2.1 pz pq).mpr am_refl)⟩

#print axioms op_shift_pattern
#print axioms op_shift_retained
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
