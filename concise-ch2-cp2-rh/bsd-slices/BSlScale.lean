import BSlColumn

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

theorem bsl_scale (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (ha : Whole Q e o a) (na : ¬ SameRow Q a o)
    (scale : ∀ q x y, rc_count Q e o q → ¬ SameRow Q q o →
      F q x → G q y → am_mul Q e o a x y) :
    BOThin Q e o G ↔ BOThin Q e o F := by
  have ra := am_star_axis w (whole_real w ha)
  constructor
  · intro thin k hk nk
    obtain ⟨b,hb,tail⟩ := thin k hk nk
    refine ⟨b,hb,?_⟩
    intro n u x y hn nn bn read ku sq
    obtain ⟨v,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    obtain ⟨z,ax,_⟩ := am_total w ra x
    have kv := packet_commute w (bsl_total w out ra scale read obs) ku ax
    exact bsl_cancel w ha na (whole_mul w (.inl hk)
      (bo_signed w (bo_sum_data w data) read) ku) (count_mul w hn hn sq)
      ax (tail n v z y hn nn bn obs kv sq)
  obtain ⟨s,hs,ns,box⟩ : ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Box Q e o a s := by
    rcases ha with h|⟨s,hs,sa⟩
    · exact ⟨a,h,na,be_self w h⟩
    exact ⟨s,hs,fun so => na ((rc_add_zero w so).mp (an_swap w sa)),
      ⟨s,hs,bo_inside w,.inr sa⟩⟩
  intro thin
  refine (be_after w).mpr ?_
  intro k hk nk
  obtain ⟨j,hj,sk⟩ := cd_mul w hs hk
  obtain ⟨b,hb,tail⟩ := (be_after w).mp thin j hj (aq_live w sk ns nk)
  refine ⟨b,hb,?_⟩
  intro n v hn nn bn obs
  obtain ⟨u,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  have se := am_one_right w (cd_axis w hs)
  exact be_reduce w hs ns hk (count_one w) hn (bo_signed w (bo_sum_data w out) obs) sk se
    (be_times w box (bsl_total w out ra scale read obs) se (tail n u hn nn bn read))

#print axioms bsl_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
