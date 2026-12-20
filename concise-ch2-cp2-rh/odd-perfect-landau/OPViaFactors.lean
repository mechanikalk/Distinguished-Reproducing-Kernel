import OPScansFar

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

/-- No prime labels are required on a two-step path. Recover the first
    one at the unit and the second one at the intermediate mark. -/
theorem op_via_factors (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b y j) :
    PrimeEquation Q e o i p ∧ ∃ q, PrimeEquation Q e o i q ∧ am_mul Q e o q p b := by
  obtain ⟨_,_,⟨_,_,_,_,_,fst,_⟩,⟨_,_,_,_,_,snd,_⟩⟩ := path
  obtain ⟨a,ha,ae⟩ := (residual_prime_iff w hi (fun _ => Iff.rfl) fst.1 (am_one_live w)).mp fst.2.1
  have ea := aq_comm w ae am_unit
  have ap : Associate Q e o i a p := ⟨e,unit_one w hi,ea⟩
  have hp := (prime_iff_atom w hi).mpr (atom_associate w hi ((prime_iff_atom w hi).mp ha) ap)
  exact ⟨hp,(residual_prime_iff w hi (fun _ => Iff.rfl) snd.1 hp.2.1).mp snd.2.1⟩

/-- Even one two-step path ending at a divisor precludes primality.
    The last cofactor may be a unit and the two steps may coincide. -/
theorem op_via_obstruction (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t p b y j)
    (bz : Divides Q e o i b z) : ¬ PrimeEquation Q e o i z := by
  intro prime
  obtain ⟨hp,q,hq,qp⟩ := op_via_factors w hi path
  obtain ⟨u,hu,bu⟩ := bz
  obtain ⟨v,pu,_⟩ := am_total w (gaussian_axis w hp.1) u
  have qv := op_reassociate w qp pu bu
  have atom := (prime_iff_atom w hi).mp prime
  obtain ⟨_,a,ha,va⟩ := (atom.2.2.2 q v hq.1 (gaussian_mul w hi hp.1 hu pu) qv).resolve_left
    ((prime_iff_atom w hi).mp hq).2.2.1
  obtain ⟨l,ua,_⟩ := am_total w (gaussian_axis w hu) a
  exact ((prime_iff_atom w hi).mp hp).2.2.1
    ⟨hp.1,l,gaussian_mul w hi hu ha ua,op_reassociate w pu ua va⟩

#print axioms op_via_factors
#print axioms op_via_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
