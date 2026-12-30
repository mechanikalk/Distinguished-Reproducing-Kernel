import AbcFoldTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z t L j I l T C : X}

/-- Once z exceeds L^(j+1), the comparison z ≤ L·t forces L^j < t.
    Thus raising the comparison to j costs at most one more factor t. -/
theorem abc_fold_limit (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (hj : rc_count Q e o j) (Lj : rpow_at Q e o L j I)
    (jl : IntrinsicSum Q j e l) (J : rpow_at Q e o L l T)
    (lt : am_mul Q e o L t C) (zC : Within Q e o z C) (Cz : Smaller Q e o T z) :
    AbcEstimate Q e o z t j e := by
  have hI := abc_power_count w hL Lj
  have LI := (rpow_step w Lj jl).mp J
  obtain ⟨g,hg,_,Ig⟩ := (abc_order w ht hI).resolve_left fun tI =>
    read_no_back w Cz (within_trans w zC
      (abc_mul_mono w hL hI (abc_within_self w L) tI lt LI))
  have hC := count_mul w hL ht lt
  obtain ⟨p,tj,hp,_⟩ := abc_power w ht nt hj
  obtain ⟨q,Cj,_⟩ := abc_power w hC (aq_live w lt nL nt) hj
  have Ip := (rpow_product w lt Lj tj).mp Cj
  rintro x y v ⟨zj,⟨u,ju,tu⟩,ey⟩
  have tv := (rpow_step w tj ju).mp
    (rpow_move w tu am_refl am_refl (am_congr w am_one_left ey am_refl am_refl))
  exact within_trans w (abc_power_mono w hz hC zC zj Cj)
    (abc_mul_mono w hI hp ⟨g,hg,Ig⟩ (abc_within_self w p) Ip tv)

#print axioms abc_fold_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
