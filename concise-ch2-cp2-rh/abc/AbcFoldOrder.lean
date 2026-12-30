import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u v d p x z l : X}

/-- If the prime degree did not divide p−1, its inverse modulo p−1
    would restore both bases from their powers. Congruence of the
    powers would then force congruence of the bases modulo p. -/
theorem abc_fold_order (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (hd : CountPrime Q e o d) (hp : CountPrime Q e o p)
    (pu : ¬ CountDvd Q e o p u) (pv : ¬ CountDvd Q e o p v)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (diff : CongruentCount Q e o p x z) (apart : ¬ CongruentCount Q e o p u v)
    (hl : rc_count Q e o l) (pred : IntrinsicSum Q l e p) :
    CountDvd Q e o d l := by
  refine (cd_decide w hd.1 hl).resolve_right ?_
  intro miss
  have nl : ¬ SameRow Q l o := fun lo =>
    hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w pred)))
  have cop : CountCoprime Q e o d l := by
    rintro a ha ⟨b,hb,ab⟩ al
    rcases hd.2.2.2 a b ha hb ab with ae|be
    · exact ae
    have ad := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
    exact (miss (cd_move w al ad am_refl)).elim
  obtain ⟨i,hi,k,di,ke⟩ := count_inverse w hd.1 hl nl cop
  obtain ⟨a,_,xi,_⟩ := rpow_total w (cd_axis w (abc_power_count w hu ux)) hi
  obtain ⟨b,_,zi,_⟩ := rpow_total w (cd_axis w (abc_power_count w hv vz)) hi
  have au := abc_lift_restore w hp hl pred hu pu (abc_power_iterate w ux xi di) ke
  have bv := abc_lift_restore w hp hl pred hv pv (abc_power_iterate w vz zi di) ke
  have ab := abc_fold_modpow w hp.1 hp.2.1 diff xi zi
  exact apart (residue_trans w hp.1 (residue_symm au) (residue_trans w hp.1 ab bv))

#print axioms abc_fold_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
