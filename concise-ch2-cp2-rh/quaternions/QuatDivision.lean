import QuatOperatorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- Both binary operations are total and single valued on coefficient
    rows. No equality of representatives is required. -/
def QuatOperations (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    (∃ u v, Aligned Q e u ∧ Aligned Q e v ∧ QuatSum Q a b c d u v ∧
      ∀ x y, QuatSum Q a b c d x y → SameRow Q u x ∧ SameRow Q v y) ∧
    ∃ u v, Aligned Q e u ∧ Aligned Q e v ∧ QuatMul Q e o a b c d u v ∧
      ∀ x y, QuatMul Q e o a b c d x y → SameRow Q u x ∧ SameRow Q v y

theorem quat_operations (w : rw_marked Q e o f M D P) : QuatOperations Q e o := by
  intro a b c d ra rb rc rd
  obtain ⟨u,ru,ac,_⟩ := ah_sum w ra rc
  obtain ⟨v,rv,bd,_⟩ := ah_sum w rb rd
  obtain ⟨x,y,rx,ry,prod⟩ := quat_mul_total w ra rb rc rd
  have law := an_group w
  exact ⟨⟨u,v,ru,rv,⟨ac,bd⟩,fun _ _ s => ⟨law.single ac s.1,law.single bd s.2⟩⟩,
    x,y,rx,ry,prod,fun _ _ => quat_mul_unique w prod⟩

def QuatDivision (Q : X → X → Prop) (e o : X) : Prop :=
  (¬ SameRow Q e o) ∧
  (∀ a b, Aligned Q e a → Aligned Q e b →
    (∃ n, QuatNorm Q e o a b n ∧ ro_real_square Q e o n ∧ am_star Q e o n n ∧
      (∀ m, QuatNorm Q e o a b m → SameRow Q n m) ∧
      (SameRow Q n o ↔ SameRow Q a o ∧ SameRow Q b o) ∧
      ∃ c d, QuatStar Q e o a b c d ∧ QuatStar Q e o c d a b ∧
        (∀ g h, QuatStar Q e o a b g h → SameRow Q c g ∧ SameRow Q d h) ∧
        QuatMul Q e o a b c d n o ∧ QuatMul Q e o c d a b n o) ∧
    (¬ (SameRow Q a o ∧ SameRow Q b o) → ∃ c d, QuatMul Q e o a b c d e o ∧
      QuatMul Q e o c d a b e o ∧
      ∀ g h, (QuatMul Q e o a b g h e o ∨ QuatMul Q e o g h a b e o) →
        SameRow Q c g ∧ SameRow Q d h)) ∧
  (∀ a b c d u v x y z, QuatMul Q e o a b c d u v → QuatNorm Q e o a b x →
    QuatNorm Q e o c d y → QuatNorm Q e o u v z → am_mul Q e o x y z) ∧
  (∀ a b c d u v A B C E U V, QuatMul Q e o a b c d u v →
    QuatStar Q e o a b A B → QuatStar Q e o c d C E →
    QuatStar Q e o u v U V → QuatMul Q e o C E A B U V)

theorem quat_division (w : rw_marked Q e o f M D P) : QuatDivision Q e o := by
  refine ⟨am_one_live w,?_,fun _ _ _ _ _ _ _ _ _ => quat_norm_product w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => quat_star_product w⟩
  intro a b ra rb
  obtain ⟨n,p⟩ := quat_norm_total w ra rb
  obtain ⟨c,d,ac,bd,r,l⟩ := quat_conjugate w p
  refine ⟨⟨n,p,quat_norm_nonnegative w p,quat_norm_fixed w p,fun _ => quat_norm_unique w p,
    quat_norm_zero w p,c,d,⟨ac,bd⟩,⟨am_star_rev w ac,an_swap w bd⟩,?_,r,l⟩,?_⟩
  · exact fun _ _ j => ⟨am_star_congr w ac j.1 am_refl,an_unique w bd j.2⟩
  intro nz
  obtain ⟨g,h,right,left⟩ := quat_inverse w ra rb nz
  refine ⟨g,h,right,left,?_⟩
  rintro x y (t|t)
  · exact quat_inverse_unique w left t
  obtain ⟨xg,yh⟩ := quat_inverse_unique w t right
  exact ⟨am_rev xg,am_rev yh⟩

def QuatCoordinates (Q : X → X → Prop) (e o i : X) : Prop :=
  (∀ x, Aligned Q e x → ∃ a b, QuatPair Q e o i a b x) ∧
  (∀ a b, am_star Q e o a a → am_star Q e o b b → ∃ x, QuatPair Q e o i a b x) ∧
  (∀ a b c d x y, QuatPair Q e o i a b x → QuatPair Q e o i c d y →
    SameRow Q x y → SameRow Q a c ∧ SameRow Q b d) ∧
  (∀ a b x u v n, QuatPair Q e o i a b x → am_mul Q e o a a u → am_mul Q e o b b v →
    IntrinsicSum Q u v n → NormAt Q e o x n) ∧
  (∀ a b, Aligned Q e a → Aligned Q e b →
    ((∀ c d u v, QuatMul Q e o a b c d u v → QuatMul Q e o c d a b u v) ↔
      am_star Q e o a a ∧ SameRow Q b o)) ∧
  (∃ k j, QuatUnits Q e o i k j) ∧
  ∀ k, IntrinsicSum Q e k o → ∀ x y, QuatMul Q e o x y x y k o ↔
    ∃ a b c u v t s, am_star Q e o a a ∧ QuatPair Q e o i b c y ∧
      am_mul Q e o i a x ∧ am_mul Q e o a a u ∧ am_mul Q e o b b v ∧
      am_mul Q e o c c t ∧ IntrinsicSum Q v t s ∧ IntrinsicSum Q u s e

theorem quat_coordinates (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    QuatCoordinates Q e o i :=
  ⟨fun _ => quat_pair_total w hi,fun _ _ => quat_pair_make w hi,
    fun _ _ _ _ _ _ => quat_pair_unique w hi,fun _ _ _ _ _ _ => quat_pair_norm w hi,
    fun _ _ => quat_center w hi,quat_units w hi,fun _ en _ _ => quat_sphere_iff w hi en⟩

#print axioms QuatOperations
#print axioms quat_operations
#print axioms QuatDivision
#print axioms quat_division
#print axioms QuatCoordinates
#print axioms quat_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
