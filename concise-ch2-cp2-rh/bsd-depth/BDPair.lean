import RHSixClass
import BPRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u v x y : X}

/-- The two reciprocal rows are conjugates. Coincidence would give
    x² = 1 = −y and hence make the third count vanish. -/
theorem bd_pair_star (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o x y) :
    am_star Q e o x y ∧ NormAt Q e o x e ∧ ¬ SameRow Q x y ∧ ¬ am_star Q e o x x := by
  have grp := an_group w
  obtain ⟨n,en⟩ := grp.reversible.onto e o
  obtain ⟨_,star,mul⟩ := sixth_norm w ⟨n,sixth_cube w pair en,sign_unit w en⟩
  have nx : ¬ SameRow Q x o := fun h => am_one_live w ((am_zero w pair.2.2).mpr (.inl h))
  have xy := am_star_move w star am_refl ((am_cancel w nx mul pair.2.2).mpr am_refl)
  have ne : ¬ SameRow Q x y := by
    intro eq
    obtain ⟨_,yb⟩ := grp.reversible.onto y o
    have be := am_congr w (sixth_square w pair yb) pair.2.2 am_refl eq
    have ey := an_swap w ((ag_rows w am_refl be am_refl).mp yb)
    have ex := (ag_rows w am_refl (am_rev eq) am_refl).mp ey
    obtain ⟨_,ee⟩ := grp.reversible.toProbeSum.total e e
    exact roc_live w (rc_succ (count_one w) ee) (raq_neg_add w ex ey ee pair.2.1) am_refl
  exact ⟨xy,⟨y,xy,pair.2.2⟩,ne,fun fixed => ne (am_star_congr w fixed xy am_refl)⟩

/-- The shared sum and product fix both rows up to exchange. -/
theorem bd_pairs (w : rw_marked Q e o f M D P)
    (pair : SixthPair Q e o x y) (other : SixthPair Q e o u v) :
    (SameRow Q u x ∧ SameRow Q v y) ∨ (SameRow Q u y ∧ SameRow Q v x) := by
  have grp := an_group w
  obtain ⟨_,xd⟩ := grp.reversible.onto x u
  have vd := az_difference w other.2.1 pair.2.1 xd
  rcases bp_pair w pair.2.2 other.2.2 xd vd with xu|yu
  · exact .inl ⟨am_rev xu,grp.cancel other.2.1
      ((ag_rows w xu am_refl am_refl).mp pair.2.1) am_refl⟩
  exact .inr ⟨am_rev yu,grp.cancel other.2.1
    ((ag_rows w yu am_refl am_refl).mp (an_swap w pair.2.1)) am_refl⟩

#print axioms bd_pair_star
#print axioms bd_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
