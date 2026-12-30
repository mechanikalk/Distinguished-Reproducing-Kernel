import RHRereadClosure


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



/-- Both presentations yield one pair with the recovered rank
    and phase comparisons as a member. -/
theorem reread_joint (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x i, T e k → T x i → (∀ t, Contact.A T k t → ¬ T x t) →
      ∀ t, Contact.A T x t → ¬ T k t) ∧
    (∀ a b x y z, RawRead T e a e x → RawRead T e b e y →
      (RawRead T e a y z ↔ RawRead T e b x z)) ∧
    (∃ x y i j, T x i ∧ T y j ∧ ¬ ∃ t, T x t ∧ T y t) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    let K := PathCompact Q e
    let L := PathPartner Q e
    hs_member K L (∃ o f, Origin Q o ∧ ∃ i n g h, Turn Q e o i ∧ IntrinsicSum Q e n o ∧ ¬ SameRow Q n e ∧
    IntrinsicSum Q e e g ∧ IntrinsicSum Q g e h ∧
    rpow_at Q e o n h n ∧ rpow_at Q e o n g e ∧
    (∀ m, rc_count Q e o m → rpow_at Q e o e m e ∧
      (rpow_at Q e o n m e ↔ (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r r m)) ∧
      (rpow_at Q e o n m n ↔ (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t e m))) ∧
    (∀ z, NormAt Q e o z e → ∃ x y c d h r u a b j, am_star Q e o x x ∧ am_star Q e o y y ∧
      IntrinsicSum Q x c o ∧ IntrinsicSum Q y d o ∧ am_star Q e o c c ∧ am_star Q e o d d ∧
      am_mul Q e o i y h ∧ IntrinsicSum Q x h z ∧ am_star Q e o i j ∧
      am_mul Q e o i x r ∧ am_mul Q e o i c u ∧
      am_mul Q e o z i a ∧ IntrinsicSum Q d r a ∧
      am_mul Q e o z j b ∧ IntrinsicSum Q y u b ∧
      hp_minor Q e o x y d x e ∧ hp_minor Q e o x y y c n) ∧
    (∀ z r, NormAt Q e o z e → NormAt Q e o r e →
      ∃ b c, am_mul Q e o z r b ∧ am_mul Q e o r b c ∧ NormAt Q e o c e ∧
        ∀ t x y a d p v, am_star Q e o r t → am_mul Q e o t x y →
          am_star Q e o y a → am_star Q e o x d → am_mul Q e o z a p →
          am_mul Q e o r p v → am_mul Q e o c d v) ∧
    ∀ (sign : Bool) (F G H : X × X × X) z p q r s y, hp_det Q e o F G H z →
      hs_preserves Q e o sign (hp_action Q e o f F G H) →
      hp_minor Q e o p q r s y → SameRow Q z y →
      NormAt Q e o z e ∧ NormAt Q e o y e ∧
      ∀ b, hp_minor Q e o p q r s b → NormAt Q e o b e) := by
  intro K L
  have sol := (reread_select h).1
  obtain ⟨o,f',_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact (hs_member_rule sol _).mp ⟨o,f',ra_origin w,single_rank w⟩

#print axioms reread_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
