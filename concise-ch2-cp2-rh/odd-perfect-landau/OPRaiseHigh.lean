import OPRaiseLength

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


/-- A base below B would place its whole scan below or at B^J,
    hence below or at B^F. This misses the divisor r > B^F. -/
theorem op_raise_high {F J B T : X} (w : rw_marked Q e o f M D P)
    (hf : CountPrime Q e o F) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hb : rc_count Q e o B) (fb : Within Q e o F B) (bt : rpow_at Q e o B F T)
    (tr : Smaller Q e o T r) (jf : Within Q e o J F)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (rz : CountDvd Q e o r z) : Within Q e o B q := by
  refine (op_bound w hb hq.1).resolve_right fun qb => ?_
  obtain ⟨g,hg,fg⟩ := fb
  have nb : ¬ SameRow Q B o := fun bo =>
    hf.2.1 (ro_proper w (roc_nonnegative w hf.1) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl bo).mp fg)).1
  obtain ⟨s,_,bj,_⟩ := rpow_total w (cd_axis w hb) (rpow_count full)
  have zs := (op_repeated_scan w hq full scan).2 B s hb qb bj
  have st := op_cap_envelope_exp w hb nb bj bt jf
  have nz := (divisor_prefix_live w (count_read_counts w scan.2).1 scan.2 scan.1).2
  exact read_no_back w tr (within_trans w (divisor_within w hr.1 nz rz) (within_trans w zs st))

#print axioms op_raise_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
