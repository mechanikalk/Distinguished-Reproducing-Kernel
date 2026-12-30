import BDPair
import RHAdjoint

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Compare a diagonal entry of either face with the diagonal at
    the unit. Each side may report on a different face. -/
def BDKeep (K L : X → X → X → Prop) (e x : X) : Prop :=
  (∃ b, K e e b ∧ K x x b) ∨ (∃ b, L e e b ∧ L x x b)

theorem bd_keep (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (star : am_star Q e o x y) :
    BDKeep K L e x ↔ am_mul Q e o x y e :=
  (diagonal_iff w kc lc (am_one_live w) (am_one_right w (am_star_axis w star))).trans
    (unit_central_both w kc lc star).symm

/-- Two retained diagonals force each complementary row to be
    the adjoint of the other. This uses no prime or shift. -/
theorem bd_both (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : Aligned Q e x) (add : IntrinsicSum Q x y e) :
    BDKeep K L e x ∧ BDKeep K L e y ↔ SixthPair Q e o x y := by
  obtain ⟨A,_,xA,_⟩ := am_star_total w rx
  have ry := az_diff_axis w rx am_unit add
  obtain ⟨B,_,yB,_⟩ := am_star_total w ry
  constructor
  · rintro ⟨left,right⟩
    have unit := (bd_keep w kc lc xA).mp left
    have other := (bd_keep w kc lc yB).mp right
    have grp := an_group w
    obtain ⟨_,ab⟩ := grp.reversible.toProbeSum.total A B
    have sum := (ag_rows w am_refl am_refl
      (am_star_congr w (ap_star_add w xA yB add ab) am_star_one am_refl)).mp ab
    obtain ⟨_,xb,_⟩ := am_total w rx B
    have eq := grp.single (ag_distrib w sum unit xb (am_one_right w rx))
      (an_swap w (ad_right w grp add xb other am_one_left))
    exact ⟨ry,add,aq_comm w (am_move w other am_refl (am_rev eq) am_refl) rx⟩
  intro pair
  have xy := (bd_pair_star w pair).1
  exact ⟨(bd_keep w kc lc xy).mpr pair.2.2,
    (bd_keep w kc lc (am_star_rev w xy)).mpr (sixth_reverse w pair).2.2⟩

#print axioms BDKeep
#print axioms bd_keep
#print axioms bd_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
