import BJtReturn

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

/-- The two marked readings resolve the same signed total. After
    cross multiplication only the new entry in the first sum survives. -/
theorem bqt_resolve (w : rw_marked Q e o f M D P) {f₁ : X}
    (hs : rc_count Q e o s) (ht : rc_count Q e o t)
    (px : am_mul Q e o p x y) (qx : am_mul Q e o q x z)
    (sl : am_mul Q e o s l a) (tv : am_mul Q e o t v b)
    (ua : IntrinsicSum Q u a y) (zb : IntrinsicSum Q z b g)
    (lr : IntrinsicSum Q l r v)
    (tp : am_mul Q e o t p i) (sq : am_mul Q e o s q j)
    (ij : IntrinsicSum Q i j k) (st : am_mul Q e o s t d)
    (tu : am_mul Q e o t u m) (sg : am_mul Q e o s g n)
    (mn : IntrinsicSum Q m n c) (dr : am_mul Q e o d r h)
    (kx : am_mul Q e o k x f₁) : IntrinsicSum Q f₁ h c := by
  have rs := cd_axis w hs
  have rt := cd_axis w ht
  obtain ⟨Y',ty,_⟩ := am_total w rt y
  obtain ⟨Z',sz,_⟩ := am_total w rs z
  obtain ⟨A',ta,_⟩ := am_total w rt a
  obtain ⟨B',sb,_⟩ := am_total w rs b
  have ma := ag_distrib w ua tu ta ty
  have zn := ag_distrib w zb sz sb sg
  have ah := ag_distrib w lr (am_compose w (aq_comm w st rt) sl ta) dr
    (am_compose w st tv sb)
  have yz := ad_right w (an_group w) ij (am_compose w tp px ty) (am_compose w sq qx sz) kx
  obtain ⟨L',az⟩ := (an_group w).reversible.toProbeSum.total A' Z'
  have lm := bp_swap w (an_swap w ma) yz az
  have lh := defect_assoc w (an_swap w az) ah zn
  exact defect_assoc w (an_swap w lm) lh mn

#print axioms bqt_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
