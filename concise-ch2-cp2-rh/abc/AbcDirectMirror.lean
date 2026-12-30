import AbcDirectReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r q m s d x y z M' S U B : X}

/-- For the odd gap at degree two, the radical of the squared
    triple is exactly the radical of (a,c,q) times the radical of b. -/
theorem abc_direct_mirror_product (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (other : AbcPoint Q e o a c q m s)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (data : AbcDirectData Q e o a b c d x y z M' S q U)
    (rb : AbcRadical Q e o b B) : am_mul Q e o s B S := by
  obtain ⟨_,⟨F,rf,rF,_⟩,_⟩ := abc_direct_reading w base (abc_leg_two_prime w two) odd data
  obtain ⟨A,ra⟩ := abc_radical_exists w base.1 base.2.2.1
  obtain ⟨C,rc⟩ := abc_radical_exists w other.2.1 other.2.2.2.1
  obtain ⟨t,AB,tC⟩ := abc_split_radical w base ra rb rc
  obtain ⟨u,AC,uF⟩ := abc_split_radical w other ra rc rf
  have axis := cd_axis w rc.1
  have Bu := raq_cross w (aq_comm w AC axis) (aq_comm w AB (cd_axis w rb.1)) (aq_comm w tC axis)
  have hs := other.2.2.2.2.2.2.2.1
  obtain ⟨K,_,Bs⟩ := cd_mul w rb.1 hs
  have KS := am_congr w (am_compose w Bu uF Bs) rF am_refl am_refl
  exact am_move w (aq_comm w Bs (cd_axis w hs)) am_refl am_refl KS

/-- In rq = s·rad(b)·U only the middle factor needs a comparison.
    Its divisibility into b puts it below c. -/
theorem abc_direct_mirror (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (other : AbcPoint Q e o a c q m s)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (data : AbcDirectData Q e o a b c d x y z M' S q U) :
    ∀ V R W, am_mul Q e o c U V → am_mul Q e o r q R →
      am_mul Q e o s V W → Within Q e o R W := by
  intro V R W cU rq sV
  obtain ⟨B,rb⟩ := abc_radical_exists w base.2.1 base.2.2.2.1
  have sB := abc_direct_mirror_product w base other two odd data rb
  have Bb := divisor_within w rb.1 base.2.2.2.1
    ((rb.2 b base.2.1).mpr (fun _ _ _ _ hit => hit))
  have Bc : Within Q e o B c := within_trans w Bb ⟨a,base.1,an_swap w base.2.2.2.2.2.1⟩
  have hs := other.2.2.2.2.2.2.2.1
  obtain ⟨L,_,sc⟩ := cd_mul w hs other.2.1
  have SL := abc_mul_mono w hs other.2.1 (abc_within_self w s) Bc sB sc
  obtain ⟨_,T,rT,SU⟩ := abc_direct_equal w base (abc_leg_two_prime w two).2.1 data
  have SR := am_move w SU am_refl am_refl (am_congr w rT rq am_refl am_refl)
  exact abc_mul_mono w (count_mul w hs rb.1 sB) data.1.2.2.2.1 SL
    (abc_within_self w U) SR (am_compose w sc cU sV)

#print axioms abc_direct_mirror_product
#print axioms abc_direct_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
