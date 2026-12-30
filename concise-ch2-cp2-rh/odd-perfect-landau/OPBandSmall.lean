import OPBandForward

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

/-- Every factor pair through the successor of the square has a member
    in the lower band. The endpoint itself uses the exact square test. -/
theorem op_band_small (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m b) (be : IntrinsicSum Q b e n)
    (pn : Within Q e o p n) (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (rs : am_mul Q e o r s p) : Within Q e o r m ∨ Within Q e o s m := by
  rcases odd_upper w be pn with pb|same
  · rcases op_bound w hr hm with rm|⟨g,hg,_,mg⟩
    · exact .inl rm
    obtain ⟨x,_,ms⟩ := cd_mul w hm hs
    have xb := op_target_bound w hs ⟨g,hg,mg⟩ ms rs pb
    exact .inr ((op_bound w hs hm).resolve_right
      (fun h => read_no_back w (op_growth_three_scale w hm nm h mm ms) xb))
  exact op_small w hm nm mm be hr hs (am_move w rs am_refl am_refl same)

#print axioms op_band_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
