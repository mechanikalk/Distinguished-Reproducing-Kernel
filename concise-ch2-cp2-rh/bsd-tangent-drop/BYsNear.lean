import BYsAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B : X} {C : X → Prop}

/-- The two positions agree or return to the given family on one line. -/
def BYsNear (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x y : X) : Prop :=
  SameRow Q x y ∨ ∃ c, C c ∧ BULine Q e o A B x y c

theorem bys_near_rev (w : rw_marked Q e o f M D P)
    (xy : BYsNear Q e o A B C x y) : BYsNear Q e o A B C y x := by
  rcases xy with eq|⟨c,cc,hit⟩
  · exact .inl (am_rev eq)
  exact .inr ⟨c,cc,byr_swap w hit⟩

theorem bys_near_out (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (nx : ¬ C x)
    (xy : BYsNear Q e o A B C x y) : ¬ C y := by
  intro cy
  apply nx
  rcases xy with eq|⟨c,cc,hit⟩
  · exact closed.2.1 y x cy (am_rev eq)
  exact closed.2.2 y c x cy cc (byr_rotate w (byr_swap w hit))

/-- Move y to x on the given line. The same old position that
    relates x to y relates the two resulting third positions. -/
theorem bys_transport (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (nx : ¬ C x)
    (xy : BYsNear Q e o A B C x y) (line : BULine Q e o A B r y z) :
    C z ∨ SameRow Q r y ∧ SameRow Q y z ∨
      ∃ t, BULine Q e o A B r x t ∧ BYsNear Q e o A B C t z := by
  have out := bys_near_out w closed nx xy
  rcases xy with eq|⟨c,cc,hit⟩
  · exact .inr (.inr ⟨z,byr_move w line am_refl (am_rev eq) am_refl,.inl am_refl⟩)
  rcases hs_row_cases w c z with cz|nz
  · exact .inl (closed.2.1 c z cc cz)
  have ny : ¬ SameRow Q c y := fun cy => out (closed.2.1 c y cc cy)
  have step : (¬ SameRow Q y z ∨ ¬ SameRow Q r y) →
      ∃ t, BULine Q e o A B r x t ∧ BYsNear Q e o A B C t z := by
    intro proper
    have rev := byr_swap w (byr_rotate w (byr_swap w hit))
    obtain ⟨t,ct,rt⟩ := bys_pass w hA hB line rev ny nz proper
    exact ⟨t,rt,.inr ⟨c,cc,byr_swap w (byr_rotate w (byr_swap w ct))⟩⟩
  rcases hs_row_cases w y z with yz|diff
  · rcases hs_row_cases w r y with ry|ne
    · exact .inr (.inl ⟨ry,yz⟩)
    exact .inr (.inr (step (.inr ne)))
  exact .inr (.inr (step (.inl diff)))

/-- Another line from the old family preserves nearness because
    both old inputs close on the same third position. -/
theorem bys_old (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (nx : ¬ C x)
    (xy : BYsNear Q e o A B C x y) (cr : C r) (line : BULine Q e o A B r y z) :
    BYsNear Q e o A B C x z := by
  rcases hs_row_cases w x z with xz|nz
  · exact .inl xz
  rcases hs_row_cases w x y with eq|ny
  · exact .inr ⟨r,cr,byr_move w (byr_rotate w (byr_swap w line)) (am_rev eq) am_refl am_refl⟩
  have nry : ¬ SameRow Q r y := fun ry => bys_near_out w closed nx xy (closed.2.1 r y cr ry)
  rcases xy with eq|⟨c,cc,hit⟩
  · exact (ny eq).elim
  obtain ⟨t,xt,rt⟩ := bys_pass w hA hB line hit ny nz (.inr nry)
  exact .inr ⟨t,closed.2.2 r c t cr cc rt,xt⟩

theorem bys_near_trans (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (nx : ¬ C x)
    (xy : BYsNear Q e o A B C x y) (yz : BYsNear Q e o A B C y z) :
    BYsNear Q e o A B C x z := by
  rcases yz with eq|⟨c,cc,hit⟩
  · rcases xy with same|⟨a,ca,line⟩
    · exact .inl (am_trans same eq)
    exact .inr ⟨a,ca,byr_move w line am_refl eq am_refl⟩
  exact bys_old w hA hB closed nx xy cc (byr_swap w (byr_rotate w hit))

#print axioms BYsNear
#print axioms bys_near_rev
#print axioms bys_near_out
#print axioms bys_transport
#print axioms bys_old
#print axioms bys_near_trans
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
