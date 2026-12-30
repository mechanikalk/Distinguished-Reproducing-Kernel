import AbcFoldMeasure
import AbcFoldLimit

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

variable {H N U V B L I T : X}

/-- The product vU can be compared with any fixed multiple of a.
    Every trial in the lower range obeys the same height estimate. -/
theorem abc_fold_bound (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (data : AbcFoldRecord Q e o H d x y z m t v a U)
    (hN : rc_count Q e o N) (vU : am_mul Q e o v U V) (Na : am_mul Q e o N a B)
    (small : Within Q e o V B) (Nd : am_mul Q e o N d L) :
    ∀ C, am_mul Q e o L t C → Within Q e o z C := by
  intro C Lt
  obtain ⟨_,_,_,_,_,_,_,_,base,out,ux,vz,_,hE,_,dE,gq,_,_,ra,rb,ab,hU,bU⟩ := data
  exact abc_fold_range w base out hd nd ux vz hE dE gq ra.1 rb.1 ab hU bU hN Na vU small Nd Lt

theorem abc_fold_bounded_tail (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hH : rc_count Q e o H)
    (data : AbcFoldRecord Q e o H d x y z m t v a U)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (vU : am_mul Q e o v U V) (Na : am_mul Q e o N a B)
    (small : Within Q e o V B) (Nd : am_mul Q e o N d L)
    (hj : rc_count Q e o j) (Lj : rpow_at Q e o L j I)
    (jl : IntrinsicSum Q j e l) (Ll : rpow_at Q e o L l T)
    (high : Smaller Q e o T z) : AbcEstimate Q e o z t j e := by
  obtain ⟨hz,_,ht,nt,_⟩ := abc_fold_counts w hH data
  have hL := count_mul w hN hd Nd
  obtain ⟨C,_,Lt⟩ := cd_mul w hL ht
  exact abc_fold_limit w hz ht nt hL (aq_live w Nd nN nd) hj Lj jl Ll Lt
    (abc_fold_bound w hd nd data hN vU Na small Nd C Lt) high

#print axioms abc_fold_bound
#print axioms abc_fold_bounded_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
