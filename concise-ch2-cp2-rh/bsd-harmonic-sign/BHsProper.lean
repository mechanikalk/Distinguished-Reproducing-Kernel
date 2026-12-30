import BHsRoot
import BHsSpan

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

/-- At every step except possibly the last, freedom of the next
    position forces the previous span to be proper. This decides
    liveness at all those positions, with no recorded ordinate test. -/
theorem bhs_proper (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (trial : BCeTrial Q e o A B i C F) (rat : ∀ x y, F x y → ZRational Q e o x) :
    (∃ G, BVPick Q e o A B i C G ∧ (∀ a, (∃ b, F a b) ↔ ∃ b, G a b)) ∨
    ((∀ z, C z) ∧ ∃ x y, F x y ∧ ¬ BULive Q e o A B x ∧
      ∀ a b, F a b → ¬ SameRow Q a x → BULive Q e o A B a) := by
  refine trial (fun i C F => (∀ x y, F x y → ZRational Q e o x) →
    (∃ G, BVPick Q e o A B i C G ∧ (∀ a, (∃ b, F a b) ↔ ∃ b, G a b)) ∨
    ((∀ z, C z) ∧ ∃ x y, F x y ∧ ¬ BULive Q e o A B x ∧
      ∀ a b, F a b → ¬ SameRow Q a x → BULive Q e o A B a)) ?_ ?_ rat
  · exact fun j jo _ => .inl ⟨fun _ _ => False,fun _ base _ => base j jo,
      fun _ => ⟨fun h => h,fun h => h⟩⟩
  intro j k H U x y prev jk free all
  rcases prev (fun a b mark => all a b (.inl mark)) with ⟨G,pick,same⟩ | ⟨full,_⟩
  · rcases bhs_live w hA hB (all x y (.inr ⟨am_refl,am_refl⟩)) with ⟨v,pt⟩ | bad
    · left
      refine ⟨BVInsert Q G x v,fun R start step =>
        step j k H G x v (pick R start step) jk pt free,?_⟩
      intro a
      constructor
      · rintro ⟨b,old|⟨ax,_⟩⟩
        · obtain ⟨c,gc⟩ := (same a).mp ⟨b,old⟩
          exact ⟨c,.inl gc⟩
        exact ⟨v,.inr ⟨ax,am_refl⟩⟩
      rintro ⟨b,old|⟨ax,_⟩⟩
      · obtain ⟨c,uc⟩ := (same a).mpr ⟨b,old⟩
        exact ⟨c,.inl uc⟩
      exact ⟨y,.inr ⟨ax,am_refl⟩⟩
    right
    refine ⟨fun _ _ closed _ seed => (bad (closed.1 x seed)).elim,
      x,y,.inr ⟨am_refl,am_refl⟩,bad,?_⟩
    rintro a b (old|⟨ax,_⟩) distinct
    · obtain ⟨c,gc⟩ := (same a).mp ⟨b,old⟩
      have prior := bv_forget w pick
      exact (bu_closed w prior.1).2.1 a (prior.2.2 a c gc)
    exact (distinct ax).elim
  exact (free.1 (full x)).elim

#print axioms bhs_proper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
