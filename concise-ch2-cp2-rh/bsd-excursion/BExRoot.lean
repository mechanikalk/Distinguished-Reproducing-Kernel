import BExCube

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

/-- The outermost mark really occurs in the list when its length
    is positive, and there is another abscissa from length two on. -/
theorem bex_root (w : rw_marked Q e o f M D P)
    (steps : BInNested Q e o A B n t i C x V H) (ni : ¬ SameRow Q i o) :
    (∃ b, V x b) ∧ (¬ SameRow Q i e → ∃ u v, V u v ∧ ¬ SameRow Q x u) := by
  refine steps (fun j z I _ => ¬ SameRow Q j o →
    (∃ b, I z b) ∧ (¬ SameRow Q j e → ∃ u v, I u v ∧ ¬ SameRow Q z u))
    (fun _ _ io _ _ ne => (ne io).elim) ?_ ni
  intro j k z u I T U b y ih jk _ no _ _ _ _ _ _ _
  refine ⟨⟨b,.inr ⟨am_refl,am_refl⟩⟩,?_⟩
  intro ne
  have nj : ¬ SameRow Q j o := fun jo => ne (am_rev ((rc_add_zero w jo).mp (an_swap w jk)))
  obtain ⟨v,zv⟩ := (ih nj).1
  exact ⟨z,v,.inl zv,fun uz => no (fun _ ok _ seed => ok.2.1 z u seed (am_rev uz))⟩

/-- A list of distinct abscissas is also a list of signed pairs. -/
theorem bex_list (list : BVList Q e o A B i V) : BCuList Q e o A B i V := by
  refine list (BCuList Q e o A B) (fun _ io => bcu_empty io) ?_
  exact fun _ _ _ _ _ prev step pt fresh =>
    bcu_insert prev step pt (fun a b hit xa _ => fresh a b hit xa)

/-- Replicate the two simultaneous grid tests and all insertions
    with the supplied signed list. No ordered independence premise
    enters this part of the comparison. -/
theorem bex_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (dirs : BVList Q e o A B i V) (list : BCuList Q e o A B s H)
    (sl : IntrinsicSum Q s e l) (pow : rpow_at Q e o n i l)
    (marks : BCuList Q e o A B s F) (apart : ∀ a b, H a b → BCuFresh Q F a b)
    (il : BORepeat Q e o (BUCoeff Q e o A B h) l I)
    (stack : BInStack Q e o (BAOnes Q e) i W)
    (pass : BInStack Q e o (BUCoeff Q e o A B h) i S) (hr : rc_count Q e o r) :
    BVOutside Q e o (fun p => BSgAt Q e o A B V G p ∧ BSgCompare Q e o A B H F I p ∧
      BSzGrid Q e o A B h i l H W S p ∧ BSzGrid Q e o A B h i l F W S p ∧
      BExJoint Q e o A B h i s V H G r p) := by
  have v := bex_list dirs
  exact bv_join w ((bsg_fit w hA hB mask nh v path).mpr am_refl)
    (bv_join w (bsg_compare w hA hB mask nh il sl list marks apart)
      (bv_join w (bsz_cube w two prime hA hB mask nh pass stack list sl pow)
        (bv_join w (bsz_cube w two prime hA hB mask nh pass stack marks sl pow)
          (bex_joint w hA hB mask nh path v list hr))))

#print axioms bex_root
#print axioms bex_list
#print axioms bex_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
