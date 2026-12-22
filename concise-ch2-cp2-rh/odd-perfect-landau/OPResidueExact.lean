import OPResidueBound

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


/-- The exact prime reading supplies the unit residue at (p+1)/2.
    The oddness of the other scan follows from its two factors. -/
theorem op_residue_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (or' : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p) (bp : SameRow Q b p)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hu : rc_count Q e o u) (ne : ¬ SameRow Q u e) (ou : ¬ CountDvd Q e o d u)
    (au : am_mul Q e o a u s) (pe : IntrinsicSum Q p e q)
    (nn : IntrinsicSum Q n n g) (qu : am_mul Q e o q u g) :
    OPResidueBound Q e o d r u n := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have dr : ¬ SameRow Q d r := fun eq => or' (cd_move w (cd_self w hd) am_refl eq)
  have rd := op_distinct_free w pd hr dr
  have zero := (multiplicity_power w hr pow d).2 (fun eq => dr (am_rev eq))
  have os := fun ds => ((count_euclid w pd (count_read_counts w power.2).1 hu au ds).resolve_right ou)
  have miss : ¬ CountDvd Q e o d s := fun ds => (multiplicity_support w pd zero).mp (os ds) am_refl
  have qd := residue_add_right w hd nd (op_odd w two hp.1 op') one pe two
  obtain ⟨x,hx,dx⟩ := residue_dvd_transport w hd (residue_symm qd) (cd_self w hd)
  obtain ⟨y,_,xu⟩ := cd_mul w hx hu
  have yn := (am_cancel w nd (op_reassociate w dx xu qu) ((ri_double w two).mpr nn)).mpr am_refl
  obtain ⟨t,_,rr⟩ := cd_mul w hr.1 hr.1
  have xe := (op_cycle_once w two hr rd pow power hp bp hx pe ((ri_double w two).mp dx) rr).1
  exact op_residue_bound w two hr pow read odd miss hu ne au hx xe
    (am_move w (aq_comm w xu (cd_axis w hu)) am_refl am_refl yn)

#print axioms op_residue_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
