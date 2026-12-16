import SignedColData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

theorem hs_col_flat (s : hs_local_plane Q e o f R)
    (p : Generation.Parallel Q M) : hs_col_action Q M := by
  refine ⟨p.total,p.onto,?_⟩
  intro x y z a b c xa yb zc
  apply (hs_col_iff s).trans
  apply Iff.trans _ (hs_col_iff s).symm
  constructor
  · rintro ⟨k,nk,xy,xz⟩
    exact ⟨k,nk,(p.compare nk xa yb).mp xy,(p.compare nk xa zc).mp xz⟩
  rintro ⟨k,nk,ab,ac⟩
  exact ⟨k,nk,(p.compare nk xa yb).mpr ab,(p.compare nk xa zc).mpr ac⟩

theorem hs_col_twins (s : hs_local_plane Q e o f R) : hs_col_action Q (SameRow Q) := by
  refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
  intro x y z a b c xa yb zc
  apply (hs_col_iff s).trans
  apply Iff.trans _ (hs_col_iff s).symm
  constructor
  · rintro ⟨k,nk,xy,xz⟩
    exact ⟨k,nk,fun t r => (xa t).symm.trans ((xy t r).trans (yb t)),
      fun t r => (xa t).symm.trans ((xz t r).trans (zc t))⟩
  rintro ⟨k,nk,ab,ac⟩
  exact ⟨k,nk,fun t r => (xa t).trans ((ab t r).trans (yb t).symm),
    fun t r => (xa t).trans ((ac t r).trans (zc t).symm)⟩

theorem hs_col_bridge (s : hs_local_plane Q e o f R)
    (d : Bridge Q Q D) : hs_col_action Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y z a b c xa yb zc
  apply (hs_col_iff s).trans
  apply Iff.trans _ (hs_col_iff s).symm
  constructor
  · rintro ⟨k,nk,xy,xz⟩
    obtain ⟨u,ku⟩ := d.left k
    exact ⟨u,fun h => nk ((d.origin ku).mpr h),
      (ir_same d ku xa yb).mp xy,(ir_same d ku xa zc).mp xz⟩
  rintro ⟨u,nu,ab,ac⟩
  obtain ⟨k,ku⟩ := d.right u
  exact ⟨k,fun h => nu ((d.origin ku).mp h),
    (ir_same d ku xa yb).mpr ab,(ir_same d ku xa zc).mpr ac⟩

/-- The site already supplies transitivity on live points.
    Both factors here still preserve the distinction of the blank. -/
theorem hs_col_path (s : hs_local_plane Q e o f R) (nx : ¬ Origin Q x) :
    ∃ D H G a, Bridge Q Q D ∧ D x a ∧ sc_pair Q H G ∧ H e a := by
  obtain ⟨a,D,d,xa,ea⟩ := hs_shift_turn s x
  obtain ⟨H,G,h,u⟩ := (hs_shift_axis s ea).resolve_left (fun z => nx ((d.origin xa).mpr z))
  exact ⟨D,H,G,a,d,xa,h,u⟩

theorem hs_col_live (s : hs_local_plane Q e o f R) (nx : ¬ Origin Q x) :
    ∃ G, hs_col_action Q G ∧ G e x := by
  obtain ⟨D,H,_,a,d,xa,h,u⟩ := hs_col_path s nx
  exact ⟨_,hs_col_chain (hs_col_flat s (hs_shift_parallel s h))
    (hs_col_bridge s d.flip),a,u,xa⟩

/-- The extra symmetry need only move one blank representative
    to one live representative. No direction of the move is specified. -/
theorem hs_col_transitive (s : hs_local_plane Q e o f R)
    (g : hs_col_action Q G) (zero : Origin Q z) (zx : G z x) (nx : ¬ Origin Q x) :
    ∀ y, ∃ T, hs_col_action Q T ∧ T o y := by
  intro y
  rcases hs_col_status s y with blank|ny
  · exact ⟨_,hs_col_twins s,hs_shift_blank s.2.1 blank⟩
  obtain ⟨_,first,ex⟩ := hs_col_live s nx
  obtain ⟨_,last,ey⟩ := hs_col_live s ny
  exact ⟨_,hs_col_chain (hs_col_chain (hs_col_twins s) g)
    (hs_col_chain (hs_col_flip first) last),x,⟨z,hs_shift_blank s.2.1 zero,zx⟩,e,ex,ey⟩

#print axioms hs_col_flat
#print axioms hs_col_twins
#print axioms hs_col_bridge
#print axioms hs_col_path
#print axioms hs_col_live
#print axioms hs_col_transitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
