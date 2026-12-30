import OPBatchPeak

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

/-- Every power of the same prime carried by x also occurs at y. -/
def OPPrimePart (Q : X → X → Prop) (e o p x y : X) : Prop :=
  ∀ k a, rpow_at Q e o p k a → CountDvd Q e o a x → CountDvd Q e o a y

theorem op_part_dvd (w : rw_marked Q e o f M D P)
    (xy : CountDvd Q e o x y) : OPPrimePart Q e o p x y :=
  fun _ _ _ ax => cd_trans w ax xy

theorem op_part_trans (first : OPPrimePart Q e o p x y)
    (second : OPPrimePart Q e o p y z) : OPPrimePart Q e o p x z :=
  fun k a pow ax => second k a pow (first k a pow ax)

/-- Combine two comparisons by reading the largest powers on
    the two sources. Their product is the largest power on xy. -/
theorem op_part_mul (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (hv : rc_count Q e o v)
    (xu : OPPrimePart Q e o p x u) (yv : OPPrimePart Q e o p y v)
    (xy : am_mul Q e o x y z) (uv : am_mul Q e o u v t) : OPPrimePart Q e o p z t := by
  obtain ⟨i,tx⟩ := tally_exists w (hit_weight w p) hx nx
  obtain ⟨j,ty⟩ := tally_exists w (hit_weight w p) hy ny
  obtain ⟨a,pi,ax⟩ := (multiplicity_greatest w hp tx).1
  obtain ⟨b,pj,by'⟩ := (multiplicity_greatest w hp ty).1
  have hb := op_period_power_count w hp.1 pj
  obtain ⟨c,_,ab⟩ := cd_mul w (op_period_power_count w hp.1 pi) hb
  obtain ⟨l,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have tz := tally_product w tx ty xy ij
  have tc := (multiplicity_power w hp (rpow_add w pi pj ij ab) p).1 am_refl
  have ct := op_pair_dvd w hb hv (xu i a pi ax) (yv j b pj by') ab uv
  intro k g pk gz
  exact cd_trans w ((multiplicity_power_test w hp tc pk).mpr
    ((multiplicity_power_test w hp tz pk).mp gz)) ct

theorem op_part_keep (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (xu : OPPrimePart Q e o p x u) (xy : am_mul Q e o x y z)
    (uy : am_mul Q e o u y t) : OPPrimePart Q e o p z t :=
  op_part_mul w hp hx nx hy ny hy xu (op_part_dvd w (cd_self w hy)) xy uy

#print axioms OPPrimePart
#print axioms op_part_dvd
#print axioms op_part_trans
#print axioms op_part_mul
#print axioms op_part_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
