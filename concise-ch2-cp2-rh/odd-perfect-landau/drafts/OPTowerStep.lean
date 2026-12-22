import OPTowerSeparate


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


/-- Two pure sums at the same positive exponent force a jump
    on the exponents of r. If q<z then r^k≤z and jk<a. -/
theorem op_tower_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (hz : CountPrime Q e o z) (nj : ¬ SameRow Q j o)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ru : rpow_at Q e o r k u) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (rb : rpow_at Q e o r a b)
    (qz : Smaller Q e o q z) (jk : am_mul Q e o j k v) :
    Within Q e o u z ∧ Smaller Q e o v a := by
  have hk := rpow_count ru
  have ha := rpow_count rb
  have hu := op_period_power_count w hr.1 ru
  have yb := (op_repeated_scan w hz second right).1 nj
  have uy := (op_repeated_scan w hq first left).2 z _ hz.1 qz second
  have ka := (op_bound w hk ha).resolve_right fun ⟨c,hc,_,ac⟩ =>
    read_no_back w yb (within_trans w (op_cap_envelope_exp w hr.1 hr.2.1 rb ru ⟨c,hc,ac⟩) uy)
  have ub := (multiplicity_power_test w hr ((multiplicity_power w hr rb r).1 am_refl) ru).mpr ka
  have uz := op_tower_separate w two hr odd hq oq hz nj first left ru second right ub qz
  refine ⟨uz,(op_bound w ha (count_mul w (rpow_count first) hk jk)).resolve_left ?_⟩
  intro av
  obtain ⟨m,_,uj,_⟩ := rpow_total w (cd_axis w hu) (rpow_count first)
  have rv := op_iterated_power w ru uj (aq_comm w jk (cd_axis w hk))
  exact read_no_back w yb (within_trans w (op_cap_envelope_exp w hr.1 hr.2.1 rb rv av)
    (op_pow_base w hu uj second uz))

#print axioms op_tower_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
