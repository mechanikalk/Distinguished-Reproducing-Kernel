import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q m d i j s : X}

/-- A prime above the cutoff cannot divide a prime at or below it.
    Their product therefore divides every common multiple. -/
theorem abc_band_pair_single (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (qm : Within Q e o q m) (mp : Smaller Q e o m p)
    (pd : CountDvd Q e o p d) (qd : CountDvd Q e o q d) :
    ∀ u, am_mul Q e o p q u → CountDvd Q e o u d := by
  have miss : ¬ CountDvd Q e o p q := fun pq =>
    read_no_back w mp (within_trans w (divisor_within w hp.1 hq.2.1 pq) qm)
  exact fun _ pq => abc_small_join w hp hq.1 miss qd pd pq

/-- For q ≤ m < p, every positive common multiple s satisfies
    d(m+1) ≤ qp ≤ s whenever d ≤ q. -/
theorem abc_band_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (qm : Within Q e o q m) (mp : Smaller Q e o m p)
    (hd : rc_count Q e o d) (dq : Within Q e o d q)
    (mi : IntrinsicSum Q m e i) (di : am_mul Q e o d i j)
    (ns : ¬ SameRow Q s o)
    (ps : CountDvd Q e o p s) (qs : CountDvd Q e o q s) : Within Q e o j s := by
  obtain ⟨u,hu,pq⟩ := cd_mul w hp.1 hq.1
  have us := abc_band_pair_single w hp hq qm mp ps qs u pq
  have ju := abc_mul_mono w hd hp.1 dq (abc_occurrence_succ w mp mi)
    di (aq_comm w pq (cd_axis w hq.1))
  exact within_trans w ju (divisor_within w hu ns us)

#print axioms abc_band_pair_single
#print axioms abc_band_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
