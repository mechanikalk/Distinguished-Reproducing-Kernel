import BRootZero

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

/-- On the selected cubic with constant n³ the opposite of n has
    zero ordinate. This uses the same cube as the contact calculation. -/
theorem broot_point (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (cube : hs_cube Q e o n B) (na : IntrinsicSum Q n a o) :
    BUPoint Q e o o B a o := by
  obtain ⟨j,nn,nj⟩ := cube
  have ha := whole_neg w (.inl hn) na
  obtain ⟨r,aj,_⟩ := am_total w (am_star_axis w (whole_real w ha)) j
  have br := ad_right w (an_group w) na nj aj am_zero_left
  exact ⟨zr_whole w ha,zr_whole w (.inl (rc_null am_refl)),r,o,r,o,o,
    ⟨j,bs_neg_sq w nn na,aj⟩,am_zero_left,(rc_add_zero w am_refl).mpr am_refl,
    an_swap w br,am_zero_left,(rc_add_zero w am_refl).mpr am_refl⟩

#print axioms broot_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
