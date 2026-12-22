import OPManyMotion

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

/-- A large prime marked in the block ending at J times l. -/
def OPManyBlock (Q : X → X → Prop) (e o F k v J p l : X) : Prop :=
  CountPrime Q e o p ∧ Smaller Q e o v p ∧
    ∃ y z a, rc_count Q e o y ∧ IntrinsicSum Q y J z ∧ am_mul Q e o J l z ∧
      OPResidueBand Q e o k a ∧ OPNearHit Q e o F y z p a

theorem op_many_succ (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (ae : IntrinsicSum Q a e x) : Within Q e o x b := by
  obtain ⟨g,hg,ng,ag⟩ := ab
  obtain ⟨r,hr,re⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨s,ar⟩ := (an_group w).reversible.toProbeSum.total a r
  have sb := (rc_add_step w re ar).mp ag
  exact ⟨r,hr,an_swap w ((rc_add_step w ae (an_swap w ar)).mpr sb)⟩

/-- Divide the predecessor of an index, so that a boundary
    index is assigned to the block it ends. -/
theorem op_many_label {J L : X} (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (hL : rc_count Q e o L) (JL : am_mul Q e o J L k)
    (band : OPResidueBand Q e o k a) :
    ∃ l y z, OPResidueBand Q e o L l ∧ rc_count Q e o y ∧ IntrinsicSum Q y J z ∧
      am_mul Q e o J l z ∧ Smaller Q e o y a ∧ Within Q e o a z := by
  obtain ⟨r,hr,re⟩ := (rc_cases band.1).resolve_left band.2.1
  obtain ⟨j,b,hj,hb,bJ,y,Jj,yb⟩ := residue_exists w hr hJ nJ
  have jL := (op_bound w hL hj).resolve_left (fun Lj =>
    read_no_back w (show Smaller Q e o r a from ⟨e,count_one w,am_one_live w,re⟩)
      (within_trans w band.2.2 (within_trans w (op_within_mul w hJ Lj JL Jj) ⟨b,hb,yb⟩)))
  obtain ⟨l,jl⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨z,_,Jl⟩ := cd_mul w hJ (rc_succ hj jl)
  have yz := ag_distrib w jl Jj (am_one_right w (cd_axis w hJ)) Jl
  obtain ⟨i,bi⟩ := (an_group w).reversible.toProbeSum.total b e
  have ya := (rc_add_step w bi yb).mpr re
  exact ⟨l,y,z,⟨rc_succ hj jl,roc_live w hj jl,op_many_succ w jL jl⟩,count_mul w hJ hj Jj,
    yz,Jl,⟨i,rc_succ hb bi,roc_live w hb bi,ya⟩,(op_shift w ya yz).mpr (op_many_succ w bJ bi)⟩

#print axioms OPManyBlock
#print axioms op_many_succ
#print axioms op_many_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
