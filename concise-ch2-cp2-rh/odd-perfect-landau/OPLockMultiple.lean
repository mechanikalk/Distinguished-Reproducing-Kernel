import OPLock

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

/-- The remainder p modulo its square gives a quotient with
    unit remainder modulo p, for the same selected row. -/
theorem op_lock_multiple (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hz : rc_count Q e o z) (pp : am_mul Q e o p p a)
    (cong : CongruentCount Q e o a z p) :
    ∃ y, rc_count Q e o y ∧ am_mul Q e o p y z ∧ CongruentCount Q e o p y e := by
  have ha := count_mul w hp.1 hp.1 pp
  have na := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨i,r,hi,hr,ra,b,ai,br⟩ := residue_exists w hz ha na
  have pa := cd_drop w hp.1 hp.1 na pp hp.2.2.1
  have rp := residue_small_eq w ha hr hp.1 ra pa
    (residue_trans w ha (residue_add_multiple w hr ha na hi ai (an_swap w br)) cong)
  obtain ⟨h,hh,pi⟩ := cd_mul w hp.1 hi
  obtain ⟨y,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨v,_,py⟩ := cd_mul w hp.1 (rc_succ hh he)
  have vz := (an_group w).single
    (ag_distrib w he (op_reassociate w pp pi ai) (am_one_right w (cd_axis w hp.1)) py)
    ((ag_rows w am_refl rp am_refl).mp br)
  exact ⟨y,rc_succ hh he,am_move w py am_refl am_refl vz,
    residue_symm (residue_add_multiple w (count_one w) hp.1 hp.2.1 hi pi (an_swap w he))⟩

#print axioms op_lock_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
