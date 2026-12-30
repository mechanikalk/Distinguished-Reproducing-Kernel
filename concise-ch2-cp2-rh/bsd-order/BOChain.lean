import BOChoice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q a d c A J s t : X}
variable {L R : X → Prop}

/-- Every accepted live rational acts reversibly on its side. The
    length is a count because the chain starts at zero and adds one. -/
theorem bo_law (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qa : IntrinsicSum Q q a o) (hd : rc_count Q e o d)
    (path : BOChain Q e o q a d c A J s L R) :
    rc_count Q e o s ∧ BNLaw Q e o L ∧ BNLaw Q e o R := by
  have three := count_prime_three w two (an_swap w en)
  have hq := zr_whole w (.inl three.1)
  have ha := zr_neg w hq qa
  have na := fun ao => three.2.1 ((rc_add_zero w ao).mp qa)
  refine path (fun i F G => rc_count Q e o i ∧ BNLaw Q e o F ∧ BNLaw Q e o G) ?_ ?_ ?_
  · exact fun _ io => ⟨rc_null io,bn_lift w (bn_square w) hq three.2.1,
      bn_lift w (bn_square w) ha na⟩
  · rintro i j F G r ⟨hi,left,right⟩ ij ⟨nr,x,U,pt,xr⟩ _
    have hr := zr_add w pt.1 (zr_whole w (.inl hd)) xr
    exact ⟨rc_succ hi ij,bn_lift w left hr nr,right⟩
  rintro i j F G r ⟨hi,left,right⟩ ij ⟨nr,B,pt⟩ _
  exact ⟨rc_succ hi ij,left,bn_lift w right pt.1 nr⟩

theorem bo_zero : BOIndependent Q e o q a d c A J o :=
  ⟨_,_,bo_chain_start am_refl⟩

theorem bo_move (w : rw_marked Q e o f M D P)
    (path : BOChain Q e o q a d c A J s L R) (st : SameRow Q s t) :
    BOChain Q e o q a d c A J t L R := by
  refine path (fun i F G => ∀ j, SameRow Q i j → BOChain Q e o q a d c A J j F G)
    (fun _ io _ ij => bo_chain_start (am_trans (am_rev ij) io)) ?_ ?_ t st
  · intro i j F G r old ij hit miss k jk
    exact bo_left (old i am_refl) ((ag_rows w am_refl am_refl jk).mp ij) hit miss
  intro i j F G r old ij hit miss k jk
  exact bo_right (old i am_refl) ((ag_rows w am_refl am_refl jk).mp ij) hit miss

/-- Remove the final choice, keeping the earlier representatives
    of both tests. A successor of a count cannot be the zero row. -/
theorem bo_pred (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (st : IntrinsicSum Q s e t)
    (hit : BOIndependent Q e o q a d c A J t) :
    BOIndependent Q e o q a d c A J s := by
  obtain ⟨L,R,path⟩ := hit
  refine (path (fun j F G => BOChain Q e o q a d c A J j F G ∧
    (IntrinsicSum Q s e j → BOIndependent Q e o q a d c A J s)) ?_ ?_ ?_).2 st
  · exact fun _ jo => ⟨bo_chain_start jo,fun sj => (roc_live w hs sj jo).elim⟩
  · intro i j F G r old ij pt miss
    exact ⟨bo_left old.1 ij pt miss,fun sj =>
      ⟨F,G,bo_move w old.1 (rc_injective w ij sj am_refl)⟩⟩
  intro i j F G r old ij pt miss
  exact ⟨bo_right old.1 ij pt miss,fun sj =>
    ⟨F,G,bo_move w old.1 (rc_injective w ij sj am_refl)⟩⟩

#print axioms bo_law
#print axioms bo_zero
#print axioms bo_move
#print axioms bo_pred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
