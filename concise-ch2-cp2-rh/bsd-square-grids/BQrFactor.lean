import BFsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m n p r t z : X}

/-- Find a prime witnessing failure of the support test by inspecting
    the prime factors of the input. -/
theorem bqr_factor (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (out : ¬ BFsInside Q e o t n) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ CountDvd Q e o p n := by
  refine count_prime_induction w hn nn (fun a => ¬ BFsInside Q e o t a →
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ CountDvd Q e o p a) ?_ ?_ out
  · intro a ae no
    refine (no ?_).elim
    intro p hp pa
    obtain ⟨b,hb,pb⟩ := cd_move w pa am_refl ae
    exact (hp.2.2.1 (factor_one w hp.1 hb pb).1).elim
  intro p a b hp ha _ prev pa no
  rcases cd_decide w hp.1 ht with hit|miss
  · obtain ⟨q,hq,qt,qa⟩ := prev (fun yes => no ((bfs_inside_mul w hp ha pa).mpr ⟨yes,hit⟩))
    exact ⟨q,hq,qt,cd_trans w qa ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩⟩
  exact ⟨p,hp,miss,a,ha,pa⟩

/-- If p exceeds the side of the square, compare pm with pr and
    cancel the same positive factor. -/
theorem bqr_small (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (_hn : rc_count Q e o n) (nz : Within Q e o n z)
    (hp : rc_count Q e o p) (big : ¬ Within Q e o p r)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) : Within Q e o m r := by
  obtain ⟨d,hd,rd|pd⟩ := rc_distance w hr hp
  · have np : ¬ SameRow Q p o :=
      fun po => big ⟨r,hr,an_swap w ((rc_add_zero w po).mpr am_refl)⟩
    obtain ⟨u,_,rp⟩ := cd_mul w hr hp
    exact be_order w hp np hm hr pm (aq_comm w rp (cd_axis w hp))
      (within_trans w nz (be_mono w hr ⟨d,hd,rd⟩ rr rp))
  exact (big ⟨d,hd,pd⟩).elim

#print axioms bqr_factor
#print axioms bqr_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
