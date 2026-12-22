import ParticleCensus

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The first entry is written at the recovered origin. Another
    representative of that row need not be the very same point. -/
theorem particle_path_total (w : rw_marked Q e o f M D₀ P) (rl : Aligned Q e l)
    (cj : rc_count Q e o j) : ∃ i a, SameRow Q j i ∧ ZCoeff Q e o l i a := by
  refine rc_induct cj (fun j => ∃ i a, SameRow Q j i ∧ ZCoeff Q e o l i a)
    (fun _ io => ⟨o,e,io,zcoeff_first⟩) ?_
  rintro j k _ ⟨i,a,ji,path⟩ jk
  have ik := (ag_rows w ji am_refl am_refl).mp jk
  have ci := zcoeff_count path
  obtain ⟨b,rb,step⟩ := zstep_total w rl ci (zcoeff_axis path) ik
  exact ⟨k,b,am_refl,zcoeff_next ci rb path step⟩

/-- Uniqueness of the normalized coefficient at an index row.
    The comparison transports both predecessors before cancellation. -/
theorem particle_path_single (w : rw_marked Q e o f M D₀ P)
    (one : ZCoeff Q e o l j a) (two : ZCoeff Q e o l k b) (jk : SameRow Q j k) :
    SameRow Q a b := by
  refine one (fun j a => ∀ k b, ZCoeff Q e o l k b → SameRow Q j k → SameRow Q a b)
    ?_ ?_ k b two jk
  · intro k b path ok
    rcases zcoeff_cases path with ⟨_,be⟩|⟨_,_,old,step⟩
    · subst b
      exact am_refl
    exact (roc_live w (zcoeff_count old) (zstep_succ step) (am_rev ok)).elim
  intro i j a b ci _ ih step k d path jk
  rcases zcoeff_cases path with ⟨ko,_⟩|⟨h,c,prev,last⟩
  · subst k
    exact (roc_live w ci (zstep_succ step) jk).elim
  obtain ⟨_,_,_,_,_,ij,jr,ir,lq,qa,prod,vb⟩ := step
  obtain ⟨_,_,_,_,_,hk,ks,hs,lp,pc,prod',vd⟩ := last
  have ih' := rc_injective w ij hk jk
  have rs := (an_group w).single ((ag_rows w jk am_refl am_refl).mp jr) ks
  have qp := (an_group w).cancel lq lp (am_congr w ir hs ih' rs)
  have vv := am_congr w prod prod' jk rs
  have nv := aq_live w prod (roc_live w ci ij) (roc_live w (rc_succ ci ij) jr)
  exact (am_cancel w nv vb (am_move w vd (am_rev vv) am_refl am_refl)).mpr
    (am_congr w qa pc qp (ih h c prev ih'))

#print axioms particle_path_total
#print axioms particle_path_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
