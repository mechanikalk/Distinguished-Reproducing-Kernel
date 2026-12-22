import OPShiftPath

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


/-- A prime norm excludes a last step, even after a change of row
    representative. -/
theorem op_shift_stop (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (prime : CountPrime Q e o r) (edge : OPShiftEdge Q e o d u v)
    (eq : SameRow Q y v) : False :=
  (op_shift_root w two edge.2.2.2.1 (am_move w yy eq eq am_refl) ce).mpr prime ⟨u,edge⟩

/-- Two chains from prime norms that finish on the same row
    have the same starting row and the same number of steps.
    No comparison of their cutoffs is needed. -/
theorem op_shift_depth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r) (prime : CountPrime Q e o r)
    (aa : am_mul Q e o a a g) (ge : IntrinsicSum Q g e b) (other : CountPrime Q e o b)
    (path : OPShiftPath Q e o d m y x k) (second : OPShiftPath Q e o d n a z l)
    (eq : SameRow Q x z) : SameRow Q y a ∧ SameRow Q k l := by
  let S := fun v j => ∀ t h, OPShiftPath Q e o d n a t h → SameRow Q v t →
    SameRow Q y a ∧ SameRow Q j h
  have same : S x k := by
    refine path S ?_ ?_
    · intro i io t h pre yt
      rcases op_shift_last pre with ⟨ta,ho⟩|⟨u,_,_,edge,_⟩
      · exact ⟨am_trans yt ta,am_trans io (am_rev ho)⟩
      exact (op_shift_stop w two yy ce prime edge yt).elim
    intro u v i j ih edge _ ie t h pre vt
    rcases op_shift_last pre with ⟨ta,_⟩|⟨s,f',before,last,_,fe⟩
    · exact (op_shift_stop w two aa ge other edge (am_rev (am_trans vt ta))).elim
    obtain ⟨ya,same⟩ := ih s f' before (op_shift_unique w two edge last vt)
    exact ⟨ya,(an_group w).single ((ag_rows w same am_refl am_refl).mp ie) fe⟩
  exact same z l second eq

#print axioms op_shift_stop
#print axioms op_shift_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
