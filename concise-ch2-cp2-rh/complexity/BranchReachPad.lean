import BranchTwinReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Raising the question allowance preserves the same output on every input. -/
theorem branch_reach_pad (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    ∀ C J i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i →
      ∀ V, inquiries C J i V → inquiries C J j V := by
  intro equal inquiries
  intro C J i j _ hj le V path
  refine path (fun a U => ∀ k, rc_count Q e o k → ¬ ro_less Q e o k a →
    inquiries C J k U) ?_ ?_ j hj le
  · intro a T _ k hk _ P leaf _
    exact leaf k T hk
  intro a b B Y Z W ha step ask left right route k hk kb P leaf split
  have ak := (branch_inquiry_next w a b k ha step hk).mp kb
  rcases rc_cases hk with ko|⟨p,hp,pk⟩
  · exact ((branch_bounds w a ha).1.2 (ro_lt_rows w ak am_refl ko)).elim
  have pa : ¬ ro_less Q e o p a := by
    intro lt
    rcases branch_cut_successor w hp pk ha ak with low|same
    · exact ro_strict w (ro_trans w low lt) am_refl
    exact ro_strict w lt (am_rev same)
  exact split p k B Y Z W hp pk ask (left p hp pa P leaf split)
    (right p hp pa P leaf split) route

#print axioms branch_reach_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
