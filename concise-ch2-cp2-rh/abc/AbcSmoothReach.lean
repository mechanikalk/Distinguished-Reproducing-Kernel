import AbcSmooth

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

/-- Equal summand rows reduce by coprimality to the sum of two units.
    Its height is its radical, so strict failure is impossible. -/
theorem abc_smooth_reach (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (kl : IntrinsicSum Q k e l)
    (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (yx : Smaller Q e o y x) : ¬ SameRow Q a b := by
  intro ab
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have aa := cd_self w point.1
  have ae := point.2.2.2.2.1 a point.1 aa (cd_move w aa am_refl ab)
  obtain ⟨d,_,small,_⟩ := abc_small_example w
  obtain ⟨cd,_,rd⟩ := abc_point_unique w point small ae (am_trans (am_rev ab) ae)
  have cr := am_trans cd (am_rev rd)
  obtain ⟨i,hi,ie⟩ := (rc_cases hr).resolve_left nr
  have er : Within Q e o e r := ⟨i,hi,an_swap w ie⟩
  have rk := rpow_move w ck cr am_refl am_refl
  exact read_no_back w yx (abc_mul_mono w (count_one w) (abc_power_count w hc ck)
    er (abc_within_self w x) am_one_left ((rpow_step w rk kl).mp rl))

#print axioms abc_smooth_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
