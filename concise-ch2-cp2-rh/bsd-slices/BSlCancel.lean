import BDsReturn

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

/-- The coefficient can have either sign. Its magnitude is at least one. -/
theorem bsl_cancel (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (na : ¬ SameRow Q a o)
    (hx : Whole Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x z) (box : Box Q e o z y) : Box Q e o x y := by
  have pos : ∀ b v, rc_count Q e o b → ¬ SameRow Q b o →
      am_mul Q e o b x v → Box Q e o v y → Box Q e o x y := by
    intro b v hb nb bx bound
    obtain ⟨t,_,bt⟩ := cd_mul w hb hy
    exact be_drop w hb nb hy hx bx bt (be_extent w (be_mono w hy (be_pos w hb nb)
      (am_one_right w (cd_axis w hy)) (aq_comm w bt (cd_axis w hy))) bound)
  rcases ha with h|⟨b,hb,ba⟩
  · exact pos a z h na ax box
  obtain ⟨v,bx,_⟩ := am_total w (cd_axis w hb) x
  have nb := fun bo => na ((rc_add_zero w bo).mp (an_swap w ba))
  exact pos b v hb nb bx (be_neg w
    (ad_right w (an_group w) (an_swap w ba) ax bx am_zero_left) box)

#print axioms bsl_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
