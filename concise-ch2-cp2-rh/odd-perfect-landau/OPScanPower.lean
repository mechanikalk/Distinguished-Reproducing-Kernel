import OPScanParameters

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


/-- A single occurrence of p in s supplies every p-power
    through p^z in the z-fold product of s. -/
theorem op_scan_power (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ps : CountDvd Q e o p s) (sz : rpow_at Q e o s z u)
    (pz : rpow_at Q e o p z v) (pi : rpow_at Q e o p i a)
    (av : Within Q e o a v) : CountDvd Q e o a u := by
  obtain ⟨r,hr,pr⟩ := ps
  obtain ⟨t,_,rz,_⟩ := rpow_total w (cd_axis w hr) (rpow_count sz)
  have vu : CountDvd Q e o v u :=
    ⟨t,op_period_power_count w hr rz,(rpow_product w pr pz rz).mp sz⟩
  have big : Smaller Q e o e p := by
    obtain ⟨j,hj,je⟩ := (rc_cases hp.1).resolve_left hp.2.1
    exact ⟨j,hj,fun jo => hp.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je))),an_swap w je⟩
  have iz := (op_bound w (rpow_count pi) (rpow_count pz)).resolve_right
    (fun zi => read_no_back w (op_pow_rise w hp.1 big pz pi zi) av)
  have tally := (multiplicity_power w hp pz p).1 am_refl
  exact cd_trans w ((multiplicity_power_test w hp tally pi).mpr iz) vu

/-- The second iteration of the g-fold product of any prime
    dominates the g-fold product of g. -/
theorem op_scan_covers (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (gg : am_mul Q e o g g z) (gv : rpow_at Q e o g g v) :
    ∃ u, rpow_at Q e o p z u ∧ Within Q e o v u := by
  have hg := rpow_count gv
  obtain ⟨j,hj,je⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have big : Smaller Q e o e p :=
    ⟨j,hj,fun jo => hp.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je))),an_swap w je⟩
  obtain ⟨b,_,pg,_⟩ := rpow_total w (cd_axis w hp.1) hg
  obtain ⟨u,_,bg,_⟩ := rpow_total w (rpow_axis w pg) hg
  exact ⟨u,op_iterated_power w pg bg gg,op_pow_base w hg gv bg (op_pow_covers w hp.1 big pg)⟩


#print axioms op_scan_power
#print axioms op_scan_covers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
