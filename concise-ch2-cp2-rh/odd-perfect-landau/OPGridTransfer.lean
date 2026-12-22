import OPGridCarry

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

/-- Accumulate both label counts on this fixed product. For an
    overlap, the two copies of p come from the same distance. -/
theorem op_grid_transfer {G : X → X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p d)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (run : OPGridRun Q e o (OPGridDist Q e o m) l G v) :
    ∃ H J a b, OPGridBins Q e o H p l a ∧ OPGridBins Q e o J p l b ∧
      OPGridPower Q e o p a b v := by
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  suffices rc_count Q e o l ∧ ∃ H J a b, OPGridBins Q e o H p l a ∧
      OPGridBins Q e o J p l b ∧ OPGridPower Q e o p a b v ∧ OPGridCarry Q e o m p r G H J by
    obtain ⟨_,H,J,a,b,left,right,pow,_⟩ := this
    exact ⟨H,J,a,b,left,right,pow⟩
  refine run (fun i F s => rc_count Q e o i ∧
    ∃ H J a b, OPGridBins Q e o H p i a ∧ OPGridBins Q e o J p i b ∧
      OPGridPower Q e o p a b s ∧ OPGridCarry Q e o m p r F H J) ?_ ?_
  · intro i io
    have blank := op_grid_empty w hp.1 io
    refine ⟨rc_null io,_,_,o,o,blank,blank,
      op_grid_power_zero w hp.1 (count_one w) am_refl am_refl,?_⟩
    exact fun _ _ _ _ _ _ _ _ ve _ _ _ ao bo =>
      op_grid_power_zero w hp.1 (count_move w (count_one w) (am_rev ve)) ao bo
  rintro i F s j c h t ⟨hi,H,J,a,b,left,right,pow,old⟩ ij hit cc sh
  obtain ⟨x,y,labels,hx,xp,hy,yp⟩ := op_grid_labels w hm nm hp hr hi
  obtain ⟨u,k,k',a',ux,uk,_,kk,ak,left'⟩ := op_grid_insert w hx left xp ij
  obtain ⟨z,l,l',b',zy,zl,_,ll,bl,right'⟩ := op_grid_insert w hy right yp ij
  have cell := old i x y u z k l c hit labels ux zy uk zl
  have pair := op_grid_power_mul w hp.1 cell cell kk ll cc
  exact ⟨rc_succ hi ij,_,_,a',b',left',right',op_grid_power_mul w hp.1 pow pair ak bl sh,
    op_grid_carry w two hm hp odd pp hr rr ge root old labels⟩

#print axioms op_grid_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
