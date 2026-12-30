import OPTenWindow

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

/-- The shared multiplier v is the entire gcd. Any additional
    common factor would supply a prime of both m and the power of p. -/
theorem op_ratio_gcd (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (hm : rc_count Q e o m)
    (free : ¬ CountDvd Q e o p m) (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (rv : am_mul Q e o r v m) (av : am_mul Q e o a v u) : CountGCD Q e o m u v := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  have nv : ¬ SameRow Q v o := fun vo => nm ((am_zero w rv).mpr (.inr vo))
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  refine op_cofactor_gcd w hm hv nv ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩
    ha (aq_comm w av (cd_axis w hv)) ?_
  intro c hc cm ca
  apply (hs_row_cases w c e).resolve_right
  intro ne
  have nc : ¬ SameRow Q c o := by
    obtain ⟨_,_,prod⟩ := cm
    exact fun co => nm ((am_zero w prod).mpr (.inl co))
  obtain ⟨q,hq,qc⟩ := count_prime_factor w hc nc ne
  have pq : ¬ SameRow Q p q := fun eq => free (cd_move w (cd_trans w qc cm) (am_rev eq) am_refl)
  have miss := (multiplicity_power w hp pow q).2 pq
  exact (multiplicity_support w hq miss).mp (cd_trans w qc ca) am_refl

#print axioms op_ratio_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
