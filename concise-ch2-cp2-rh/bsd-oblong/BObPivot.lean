import BObWeight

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At the spacing immediately preceding the cut the main term
    is twice the positive endpoint successor. A nonnegative
    remainder cannot bring it back to zero. -/
theorem bob_pivot (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : IntrinsicSum Q d e r) (rs : IntrinsicSum Q r e s) (rs' : am_mul Q e o r s N)
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v) : ¬ SameRow Q v o := by
  intro vo
  have grp := an_group w
  obtain ⟨p,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨b,hb,Np⟩ := cd_mul w (rc_succ hn nN) (rc_succ (count_one w) two)
  obtain ⟨a,_,dd⟩ := cd_mul w hd hd
  have dv := am_move w (am_zero_right w (cd_axis w hd)) am_refl (am_rev vo) am_refl
  obtain ⟨l,hl,_,bl⟩ := bob_weight w (rc_succ hd dr) rs rs' hn nN hd nd (count_one w)
    dr two read am_one_left Np dv (grp.reversible.toProbeSum.zero (ra_origin w) o).1 dd
  exact aq_live w Np (roc_live w hn nN) (ri_two_live w two)
    (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hl) bl).1

#print axioms bob_pivot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
