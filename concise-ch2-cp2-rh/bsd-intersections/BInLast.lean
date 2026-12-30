import BInStack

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The value at m in the current row, followed by zeros at m
    in every further proper scan. -/
def BInLast (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m x : X) : Prop :=
  (∀ v, G m v → SameRow Q v x) ∧
  ∀ k H, BInStack Q e o G k H → ∀ v, BInPass Q e o H m v → SameRow Q v o

theorem bin_later (w : rw_marked Q e o f M D P)
    (last : BInLast Q e o G m x) (path : BInStack Q e o (BInPass Q e o G) i H) :
    (∃ k, BInStack Q e o G k H) ∧ (∀ v, H m v → SameRow Q v o) ∧
      ∀ v, BInPass Q e o H m v → SameRow Q v o := by
  have plus := (an_group w).reversible.toProbeSum.total
  have first : BInStack Q e o G o G := bin_begin am_refl
  refine path (fun _ U => (∃ k, BInStack Q e o G k U) ∧ (∀ v, U m v → SameRow Q v o) ∧
    ∀ v, BInPass Q e o U m v → SameRow Q v o) ?_ ?_
  · intro _ _
    obtain ⟨j,oj⟩ := plus o e
    have step := bin_more first oj
    exact ⟨⟨j,step⟩,last.2 _ _ first,last.2 _ _ step⟩
  rintro _ _ _ ⟨⟨k,prev⟩,_,zero⟩ _
  obtain ⟨j,kj⟩ := plus k e
  have step := bin_more prev kj
  exact ⟨⟨j,step⟩,zero,last.2 _ _ step⟩

theorem bin_follow (w : rw_marked Q e o f M D P)
    (head : BInStack Q e o F i G) (tail : BInStack Q e o G j H) :
    ∃ k, BInStack Q e o F k H := by
  refine tail (fun _ U => ∃ k, BInStack Q e o F k U) (fun _ _ => ⟨i,head⟩) ?_
  rintro _ _ _ ⟨k,old⟩ _
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  exact ⟨l,bin_more old kl⟩

theorem bin_full (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (atM : ∀ v, G m v → SameRow Q v x)
    (next : ∀ v, BInPass Q e o G m v → SameRow Q v o)
    (full : BODiv Q e o G m y) : SameRow Q y x := by
  obtain ⟨u,mu⟩ := src.1 m hm nm
  obtain ⟨v,mv⟩ := (bin_data w src).1 m hm nm
  exact am_trans (am_rev ((rc_add_zero w (next v mv)).mp
    (bin_add w src hm nm mu mv full))) (atM u mu)

#print axioms BInLast
#print axioms bin_later
#print axioms bin_follow
#print axioms bin_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
