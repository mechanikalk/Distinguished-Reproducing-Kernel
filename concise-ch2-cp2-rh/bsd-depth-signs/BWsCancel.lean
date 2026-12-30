import BMdReturn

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

/-- Compare the upper and lower estimates on one mean. With
    n = 2m and k = 2gq we may cancel the positive common length. -/
theorem bws_cancel (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (gg : IntrinsicSum Q g g j) (jq : am_mul Q e o j q k)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : IntrinsicSum Q m m n)
    (hu : rc_count Q e o u) (gu : am_mul Q e o g u h) (ht : rc_count Q e o t)
    (mu : am_mul Q e o m u r) (qa : am_mul Q e o q a y)
    (ka : am_mul Q e o k a v) (nt : am_mul Q e o n t z)
    (low : Within Q e o r y) (high : Within Q e o v z) : Within Q e o h t := by
  have hj := count_add w hg hg gg
  have hn := count_add w hm hm mn
  have nn := fun no => nm (ro_proper w (roc_nonnegative w hm)
    (roc_nonnegative w hm) ((ag_rows w am_refl am_refl no).mp mn)).1
  have hh := count_mul w hg hu gu
  obtain ⟨b,_,mh⟩ := cd_mul w hm hh
  obtain ⟨c,_,nh⟩ := cd_mul w hn hh
  have gr := packet_commute w mu gu mh
  have doubled := ad_right w (an_group w) mn mh mh nh
  obtain ⟨d,_,jr⟩ := cd_mul w hj (count_mul w hm hu mu)
  have dc := (an_group w).single (ad_right w (an_group w) gg gr gr jr) doubled
  have jc := am_move w jr am_refl am_refl dc
  exact be_order w hn nn hh ht nh nt
    (within_trans w (be_mono w hj low jc (bhc_assoc w jq qa ka)) high)

#print axioms bws_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
