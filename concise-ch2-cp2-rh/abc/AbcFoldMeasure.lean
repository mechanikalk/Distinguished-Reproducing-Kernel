import AbcFoldRecord
import AbcFoldRatio
import AbcFoldExchange
import AbcFoldSlack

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

variable {H U V W A R L B C S : X}

/-- The product of vU with the large-prime part of xyz lies
    between az/d and az. No restriction is placed on U. -/
theorem abc_fold_measure (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (data : AbcFoldRecord Q e o H d x y z m t v a U)
    (vU : am_mul Q e o v U V) (tV : am_mul Q e o t V W)
    (az : am_mul Q e o a z A) (dW : am_mul Q e o d W R) :
    Within Q e o W A ∧ Within Q e o A R := by
  obtain ⟨_,_,_,_,_,_,_,_,base,out,ux,vz,_,hE,_,dE,gq,_,_,ra,rb,ab,hU,bU⟩ := data
  exact abc_fold_ratio w base out hd nd ux vz hE dE gq ra.1 rb.1 ab hU bU vU tV az dW

/-- Passing from the height comparison to a bound on repetitions
    costs no factor. The return direction costs d^(j+1). -/
theorem abc_fold_repeats (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hH : rc_count Q e o H)
    (data : AbcFoldRecord Q e o H d x y z m t v a U)
    (vU : am_mul Q e o v U V) (jl : IntrinsicSum Q j e l)
    (Vl : rpow_at Q e o V l L) (al : rpow_at Q e o a l B)
    (Bz : am_mul Q e o B z C) (dl : rpow_at Q e o d l S) :
    (AbcEstimate Q e o z t j e → Within Q e o L C) ∧
    (Within Q e o L C → AbcEstimate Q e o z t j S) := by
  obtain ⟨hz,nz,ht,_,hv,_,ha,na,hU,_⟩ := abc_fold_counts w hH data
  have hV := count_mul w hv hU vU
  obtain ⟨W,hW,tV⟩ := cd_mul w ht hV
  obtain ⟨A,_,az⟩ := cd_mul w ha hz
  obtain ⟨R,_,dW⟩ := cd_mul w hd hW
  obtain ⟨WA,AR⟩ := abc_fold_measure w hd nd data vU tV az dW
  obtain ⟨T,hT,dt⟩ := cd_mul w hd ht
  refine ⟨abc_fold_exchange w hz nz ht ha hV tV az WA jl Vl al Bz,?_⟩
  intro bound
  exact abc_fold_slack w ht hd dt jl dl
    (abc_fold_exchange_back w hz nz hT ha na hV (am_compose w dt tV dW) az AR jl Vl al Bz bound)

/-- If vU exceeds Na, then z already exceeds N. -/
theorem abc_fold_above (w : rw_marked Q e o f M D P) {N : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hH : rc_count Q e o H)
    (data : AbcFoldRecord Q e o H d x y z m t v a U)
    (hN : rc_count Q e o N) (vU : am_mul Q e o v U V) (Na : am_mul Q e o N a B)
    (large : Smaller Q e o B V) : Smaller Q e o N z := by
  obtain ⟨hz,nz,ht,nt,hv,nv,ha,na,hU,nU⟩ := abc_fold_counts w hH data
  have hV := count_mul w hv hU vU
  obtain ⟨W,hW,tV⟩ := cd_mul w ht hV
  obtain ⟨A,_,az⟩ := cd_mul w ha hz
  obtain ⟨R,_,dW⟩ := cd_mul w hd hW
  have WA := (abc_fold_measure w hd nd data vU tV az dW).1
  have VW := divisor_within w hV (aq_live w tV nt (aq_live w vU nv nU))
    ⟨t,ht,aq_comm w tV (cd_axis w hV)⟩
  refine (abc_order w hz hN).resolve_left ?_
  intro zN
  exact read_no_back w large (within_trans w VW (within_trans w WA
    (abc_mul_mono w ha hN (abc_within_self w a) zN az (aq_comm w Na (cd_axis w ha)))))

#print axioms abc_fold_measure
#print axioms abc_fold_repeats
#print axioms abc_fold_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
