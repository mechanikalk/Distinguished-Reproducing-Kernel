import BFsBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a n p v : X} {F G H : X → X → Prop} {C : X → Prop}

theorem bfs_keep (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (ok : BFsTest Q e o C) :
    BOData Q e o (BFsKeep Q o C F) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn nn
    rcases ok.1 n hn nn with yes|no
    · obtain ⟨x,nx⟩ := src.1 n hn nn
      exact ⟨x,.inl ⟨yes,nx⟩⟩
    exact ⟨o,.inr ⟨no,am_refl⟩⟩
  · rintro n x hn nn (⟨_,nx⟩|⟨_,xo⟩)
    · exact src.2.1 n x hn nn nx
    exact bo_whole w (.inl (rc_null am_refl)) (am_rev xo)
  rintro n m x y hn nn nm (⟨yes,nx⟩|⟨no,xo⟩) (⟨hit,my⟩|⟨miss,yo⟩)
  · exact src.2.2 n m x y hn nn nm nx my
  · exact (miss ((ok.2 n m hn nn nm).mp yes)).elim
  · exact (no ((ok.2 n m hn nn nm).mpr hit)).elim
  exact am_trans xo (am_rev yo)

/-- A stride takes the support test along with the reading. A miss
    still has value zero whether or not its endpoint is retained. -/
theorem bfs_keep_stride (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (sub : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → H d x → BFsKeep Q o C F d x)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (read : BKStride Q e o H p n v) :
    BFsKeep Q o C (BKStride Q e o F p) n v := by
  rcases read with ⟨d,hd,pd,dv⟩|⟨miss,vo⟩
  · have nd : ¬ SameRow Q d o := fun h =>
      nn (am_congr w pd (am_zero_right w (cd_axis w hp.1)) am_refl h)
    have test := stable d n hd nd pd
    rcases sub d v hd nd dv with ⟨yes,hit⟩|⟨no,vo⟩
    · exact .inl ⟨test.mp yes,.inl ⟨d,hd,pd,hit⟩⟩
    exact .inr ⟨fun yes => no (test.mpr yes),vo⟩
  rcases ok.1 n hn nn with yes|no
  · exact .inl ⟨yes,.inr ⟨miss,vo⟩⟩
  exact .inr ⟨no,vo⟩

/-- The two preceding strides share the endpoint's decision, so the
    full filter equation survives the restriction. -/
theorem bfs_filter (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (rel : BEFilter Q e o p a F G) :
    BEFilter Q e o p a (BFsKeep Q o C F) (BFsKeep Q o C G) := by
  intro n x y z t hn nn left first second right
  have step : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o →
      BKStride Q e o (BFsKeep Q o C F) p d u → BFsKeep Q o C (BKStride Q e o F p) d u :=
    fun _ _ => bfs_keep_stride w hp ok stable (fun _ _ _ _ r => r)
  have mid := step n y hn nn first
  have last := bfs_keep_stride w hp ok stable step hn nn second
  rcases left with ⟨yes,nx⟩|⟨no,xo⟩
  · exact rel n x y z t hn nn nx (mid.resolve_right (fun h => h.1 yes)).2
      (last.resolve_right (fun h => h.1 yes)).2 (right.resolve_right (fun h => h.1 yes)).2
  have yo := (mid.resolve_left (fun h => no h.1)).2
  have zo := (last.resolve_left (fun h => no h.1)).2
  have to' := (right.resolve_left (fun h => no h.1)).2
  exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev zo) am_refl,
    am_move w (am_zero_right w (am_star_axis w (whole_real w ha))) am_refl (am_rev yo) am_refl,
    (rc_add_zero w am_refl).mpr xo,(rc_add_zero w am_refl).mpr to'⟩

/-- Restricting a difference keeps the same two inputs or zeroes both. -/
theorem bfs_diff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (rel : BSpDiff Q e o p F G) :
    BSpDiff Q e o p (BFsKeep Q o C F) (BFsKeep Q o C G) := by
  intro n x y t hn nn left first right
  have mid := bfs_keep_stride (F:=F) w hp ok stable (fun _ _ _ _ r => r) hn nn first
  rcases left with ⟨yes,nx⟩|⟨no,xo⟩
  · exact rel n x y t hn nn nx (mid.resolve_right (fun h => h.1 yes)).2
      (right.resolve_right (fun h => h.1 yes)).2
  have yo := (mid.resolve_left (fun h => no h.1)).2
  have to' := (right.resolve_left (fun h => no h.1)).2
  exact (rc_add_zero w yo).mpr (am_trans to' (am_rev xo))

#print axioms bfs_keep
#print axioms bfs_keep_stride
#print axioms bfs_filter
#print axioms bfs_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
