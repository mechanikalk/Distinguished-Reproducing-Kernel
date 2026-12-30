import BClDilationBase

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

/-- Multiplication by a common count preserves the order between
    magnitudes and the alternative for the two signs. -/
theorem bcl_dilate_pos (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (at' : am_mul Q e o a t x) (bt : am_mul Q e o b t y)
    (sign :
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q a u o ∧ rc_count Q e o b ∧ Within Q e o u b) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q b u o ∧ rc_count Q e o a ∧ Within Q e o a u)) :
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ rc_count Q e o y ∧ Within Q e o u y) ∨
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q y u o ∧ rc_count Q e o x ∧ Within Q e o x u) := by
  have rt := cd_axis w ht
  rcases sign with ⟨u,hu,au,hb,ub⟩|⟨u,hu,bu,ha,au⟩
  · obtain ⟨v,hv,ut⟩ := cd_mul w hu ht
    exact .inl ⟨v,hv,ad_right w (an_group w) au at' ut am_zero_left,count_mul w hb ht bt,
      be_mono w ht ub (aq_comm w ut rt) (aq_comm w bt rt)⟩
  obtain ⟨v,hv,ut⟩ := cd_mul w hu ht
  exact .inr ⟨v,hv,ad_right w (an_group w) bu bt ut am_zero_left,count_mul w ha ht at',
    be_mono w ht au (aq_comm w at' rt) (aq_comm w ut rt)⟩

/-- The cofactor is signed. If negative, it interchanges the two
    sign alternatives while retaining the same comparison. -/
theorem bcl_dilate (w : rw_marked Q e o f M D P) (ht : Whole Q e o t)
    (at' : am_mul Q e o a t x) (bt : am_mul Q e o b t y)
    (sign :
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q a u o ∧ rc_count Q e o b ∧ Within Q e o u b) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q b u o ∧ rc_count Q e o a ∧ Within Q e o a u)) :
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ rc_count Q e o y ∧ Within Q e o u y) ∨
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q y u o ∧ rc_count Q e o x ∧ Within Q e o x u) := by
  rcases ht with ht|⟨r,hr,rt⟩
  · exact bcl_dilate_pos w ht at' bt sign
  obtain ⟨c,ar,_⟩ := am_total w (ad_axis w at') r
  obtain ⟨d,br,_⟩ := am_total w (ad_axis w bt) r
  have cx := ag_distrib w rt ar at' (am_zero_right w (ad_axis w at'))
  have dy := ag_distrib w rt br bt (am_zero_right w (ad_axis w bt))
  rcases bcl_dilate_pos w hr ar br sign with ⟨u,hu,cu,hd,ud⟩|⟨u,hu,du,hc,cu⟩
  · have xu := an_unique w cx cu
    exact .inr ⟨d,hd,an_swap w dy,count_move w hu (am_rev xu),
      within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xu⟩ ud⟩
  have uy := an_unique w du dy
  exact .inl ⟨c,hc,an_swap w cx,count_move w hu uy,
    within_trans w cu ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uy⟩⟩

#print axioms bcl_dilate_pos
#print axioms bcl_dilate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
