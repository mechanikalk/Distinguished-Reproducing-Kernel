import OPNestThresholdUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Add one nonunit cofactor unless its row is already present.
    The number of rows grows by at most one. -/
theorem op_nest_threshold_push {B : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o B k u)
    (all : ∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e)
    (ki : Within Q e o k i) (ij : IntrinsicSum Q i e j)
    (hq : rc_count Q e o q) (ne : ¬ SameRow Q q e) :
    ∃ C l v, OPRowProduct Q e o C l v ∧ (∀ c, C c → rc_count Q e o c ∧ ¬ SameRow Q c e) ∧
      Within Q e o l j ∧ (∀ b, B b → C b) ∧ ∃ c, C c ∧ SameRow Q c q := by
  rcases op_nest_threshold_seen w prod q with seen|fresh
  · exact ⟨B,k,u,prod,all,within_trans w ki ⟨e,count_one w,ij⟩,fun _ h => h,seen⟩
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨v,_,qu⟩ := cd_mul w hq (op_row_counts w prod).2
  let C := fun (c : X) => B c ∨ SameRow Q c q
  have drop : ∀ b, B b ↔ C b ∧ ¬ SameRow Q b q := by
    intro b
    exact ⟨fun h => ⟨Or.inl h,fresh b h⟩,fun h => Or.resolve_right h.1 h.2⟩
  have add : OPRowProduct Q e o C l v := op_row_push (S := C) hq (Or.inr am_refl) drop prod kl qu
  refine ⟨C,l,v,add,?_,(op_shift w (an_swap w kl) (an_swap w ij)).mpr ki,
    fun _ h => Or.inl h,q,Or.inr am_refl,am_refl⟩
  intro c hit
  rcases hit with old|cq
  · exact all c old
  exact ⟨count_move w hq (am_rev cq),fun ce => ne (am_trans (am_rev cq) ce)⟩

#print axioms op_nest_threshold_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
