import AbcWindowZero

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

variable {H : X}

/-- The same exponent must return all units through H and cover
    all multiplicities at every positive modulus through H. -/
def AbcWindow (Q : X → X → Prop) (e o H t : X) : Prop :=
  rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ Within Q e o H t ∧ AbcFoldPeriod Q e o H t

theorem abc_window_clock (w : rw_marked Q e o f M D P) (hH : rc_count Q e o H) :
    ∃ t, AbcWindow Q e o H t := by
  obtain ⟨d,hd,nd,_,all⟩ := abc_fold_minimum w hH
  obtain ⟨j,Hj⟩ := (an_group w).reversible.toProbeSum.total H e
  have hj := rc_succ hH Hj
  obtain ⟨t,ht,dj⟩ := cd_mul w hd hj
  have nt := aq_live w dj nd (roc_live w hH Hj)
  have jt := divisor_within w hj nt ⟨d,hd,aq_comm w dj (cd_axis w hj)⟩
  exact ⟨t,ht,nt,within_trans w ⟨e,count_one w,Hj⟩ jt,(all t ht).mpr ⟨j,hj,dj⟩⟩

/-- A zero reading recognizes support, without testing a prime in
    the definition of the reading. -/
theorem abc_window_smooth (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nH : Within Q e o n H) (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x) :
    CongruentCount Q e o n x o ↔ AbcSmooth Q e o s n := by
  obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
  have hit := (abc_window_zero w hn nn (within_trans w nH clock.2.2.1) hs sx rad).trans
    (rad.2 s hs)
  constructor
  · intro zero
    have all := hit.mp (residue_zero_dvd w hn zero)
    exact ⟨hn,nn,fun p hp => all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp)⟩
  intro smooth
  obtain ⟨k,hk,nk⟩ := hit.mpr
    (fun p hp np cover => smooth.2.2 p ((count_image_prime w hp np).mpr cover))
  have ox := ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1
  exact residue_symm (residue_add_multiple w (rc_null am_refl) hn nn hk nk ox)

/-- A unit reading recognizes coprimality. -/
theorem abc_window_one (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nH : Within Q e o n H) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (sx : rpow_at Q e o s t x) :
    CongruentCount Q e o n x e ↔ CountCoprime Q e o n s := by
  refine ⟨?_,fun cop => clock.2.2.2 n s x hn nn nH hs cop sx⟩
  intro xe
  obtain ⟨y,hy,ye⟩ := (rc_cases (abc_power_count w hs sx)).resolve_left (abc_power_live w hs ns sx)
  have ey := an_swap w ye
  exact (abc_window_unit w clock.2.2.2 hn nn nH hs sx ey hy clock.2.1).mp
    (residue_gap_dvd w hn hy ey (residue_symm xe))

#print axioms AbcWindow
#print axioms abc_window_clock
#print axioms abc_window_smooth
#print axioms abc_window_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
