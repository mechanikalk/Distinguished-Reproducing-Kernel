import RHReachGram

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- In the same selected pair, record the scalar spectrum, signed
    cell duality, and centered principal minors. -/
theorem reach_joint (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ x y, T x y → T y x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨
      ∃ o, (∀ t, ¬ T o t) ∧ Contact.Agree T k x o) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧
      ∀ x z i u v, T x i → T z i → ContactPath T a k x u → ContactPath T a k z v →
        ∃ j, (∀ l, Contact.A T l i → Contact.A T l j) ∧ T u j ∧ T v j) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    let K := PathCompact Q e
    let L := PathPartner Q e
    hs_member K L (∃ o, Origin Q o ∧
    (∀ n, rc_count Q e o n →
    ∃ l m p, IntrinsicSum Q n e m ∧ IntrinsicSum Q m e p ∧ am_mul Q e o n p l ∧
      ZGrid Q e o n l ∧ ZResponse Q e o K L l (ZCoeff Q e o l) ∧
      ZDegree Q e o n (ZCoeff Q e o l) ∧
      ∀ b T, Aligned Q e b → ZResponse Q e o K L b T →
        (ZDegree Q e o n T ↔ b = l) ∧
        (ZDegree Q e o n T → ∀ j a, T j a ↔ ZCoeff Q e o l j a)) ∧
    (∃ i j c d n, SixCounts Q e i j c d n ∧
    ∀ l r s u v, BandCell Q e o l r s u v →
      BandCell Q e o l v u s r ∧
      ∃ a k z b t g, BandLabel Q r v a k ∧ CentralWeight Q a k z ∧
        BandLabel Q v r b k ∧ CentralWeight Q b k t ∧
        IntrinsicSum Q a b g ∧ IntrinsicSum Q g k o ∧ IntrinsicSum Q z t o ∧
        ∀ x, Whole Q e o x →
        ∃ y p q, IntrinsicSum Q x y o ∧ IntrinsicSum Q x z p ∧ IntrinsicSum Q y t q ∧
          IntrinsicSum Q p q o ∧
          (WeightTrivial Q e o p ↔ WeightMultiple Q e o n p) ∧
          (WeightTrivial Q e o q ↔ WeightMultiple Q e o n q) ∧
          (WeightTrivial Q e o p ↔ WeightTrivial Q e o q)) ∧
    (∀ (sign : Bool) (A B C : X × X) d, GramNormalized Q e o sign A B C d →
    ∃ x u y z v t a b c r s l m na nb nc j p k,
      OutgoingRatio Q e o (hs_form Q e o sign) A B x ∧
      OutgoingRatio Q e o (hs_form Q e o sign) A C u ∧
      OutgoingRatio Q e o (hs_form Q e o sign) B A y ∧
      OutgoingRatio Q e o (hs_form Q e o sign) B C z ∧
      OutgoingRatio Q e o (hs_form Q e o sign) C A v ∧
      OutgoingRatio Q e o (hs_form Q e o sign) C B t ∧
      GramTriangle Q e o sign A B C a b c r d ∧ am_star Q e o r s ∧
      hp_minor Q e o o x y o na ∧ hp_minor Q e o o z t o nb ∧ hp_minor Q e o o v u o nc ∧
      IntrinsicSum Q a b l ∧ IntrinsicSum Q c l m ∧
      IntrinsicSum Q na nb j ∧ IntrinsicSum Q nc j p ∧ IntrinsicSum Q m p o ∧
      hp_det Q e o (o,x,u) (y,o,z) (v,t,o) k ∧ IntrinsicSum Q r s k ∧
      ∀ h q, Aligned Q e h →
        (GramCharacteristic Q e o sign A B C h q ↔ RankCubic Q e o a b c r s h q))) := by
  intro K L
  have sol := (reach_select h).1
  obtain ⟨_,_,_,pin⟩ := reach_marked.mpr h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact (hs_member_rule sol _).mp
    ⟨o,ra_origin w,reach_degree w pin k' l',reach_dual w,reach_minors w⟩

#print axioms reach_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
