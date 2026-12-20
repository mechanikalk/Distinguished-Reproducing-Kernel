import AbcOutputEntry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b k l z U W Y : X}

/-- Restrict the output comparison to a fixed repeated factor z of c. -/
def AbcOutputSlice (Q : X → X → Prop) (e o k l z a b j : X) : Prop :=
  rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
  ∃ c n r t u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧
    am_mul Q e o j r t ∧ rpow_at Q e o t l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v

theorem abc_output_slice
    (zY : Within Q e o z Y) (bound : AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y)) :
    AbcAtMost Q e o W (AbcOutputSlice Q e o k l z) := by
  refine abc_fewer bound ?_
  rintro a b j ⟨hj,nj,c,n,r,t,u,v,point,cz,jr,tl,ck,ex⟩
  exact ⟨hj,nj,c,n,r,z,t,u,v,point,cz,zY,jr,tl,ck,ex⟩

/-- At a fixed pair, the successors of the indices below W+1 would
    give W+1 distinct entries if every positive label through W+1 fit. -/
theorem abc_output_fill (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W) (wu : IntrinsicSum Q W e U)
    (cap : AbcAtMost Q e o W (AbcOutputSlice Q e o k l z))
    (fill : ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j U →
      AbcOutputSlice Q e o k l z a b j) : False := by
  refine read_no_back w (show Smaller Q e o W U from ⟨e,count_one w,am_one_live w,wu⟩)
    (cap U (fun i _ _ j => IntrinsicSum Q i e j) (rc_succ hW wu) ?_ ?_)
  · rintro i hi ⟨g,hg,ng,ig⟩
    obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    have jU : Within Q e o j U :=
      ⟨d,hd,an_swap w (az_rotate w de (an_swap w ij) (an_swap w ig))⟩
    exact ⟨a,b,j,ij,fill j (rc_succ hi ij) (roc_live w hi ij) jU⟩
  exact fun _ _ _ _ _ _ _ _ ij ts _ _ js => rc_injective w ij ts js

#print axioms AbcOutputSlice
#print axioms abc_output_slice
#print axioms abc_output_fill
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
