import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c x z u v s t j : X}

/-- Each square is bounded by its cube. Writing c = a + g with g
    positive splits c⁴ into a·c³ and g·c³, which cover the two cubes. -/
theorem abc_band_room (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (na : ¬ SameRow Q a o) (ac : Smaller Q e o a c)
    (aa : am_mul Q e o a a x) (cc : am_mul Q e o c c z)
    (ax : am_mul Q e o a x u) (cz : am_mul Q e o c z v)
    (zz : am_mul Q e o z z j) (sum : IntrinsicSum Q x z s) (uv : IntrinsicSum Q u v t) :
    Within Q e o s j ∧ Within Q e o t j ∧ Within Q e o c j := by
  obtain ⟨g,hg,ng,ag⟩ := ac
  obtain ⟨k,hk,ka⟩ := (rc_cases ha).resolve_left na
  obtain ⟨l,hl,lg⟩ := (rc_cases hg).resolve_left ng
  have ea : Within Q e o e a := ⟨k,hk,an_swap w ka⟩
  have eg : Within Q e o e g := ⟨l,hl,an_swap w lg⟩
  have ac' : Within Q e o a c := ⟨g,hg,ag⟩
  have hx := count_mul w ha ha aa
  have hz := count_mul w hc hc cc
  have hv := count_mul w hc hz cz
  have xu := abc_mul_mono w (count_one w) hx ea (abc_within_self w x) am_one_left ax
  have zv := abc_mul_mono w (count_one w) hz (within_trans w ea ac') (abc_within_self w z)
    am_one_left cz
  have st := abc_slope_add w xu zv sum uv
  have xz := abc_mul_mono w ha hc ac' ac' aa cc
  obtain ⟨p,_,av⟩ := cd_mul w ha hv
  obtain ⟨q,_,gv⟩ := cd_mul w hg hv
  have up := abc_mul_mono w ha hv (abc_within_self w a) (within_trans w xz zv) ax av
  have vq := abc_mul_mono w (count_one w) hv eg (abc_within_self w v) am_one_left gv
  have cv := aq_comm w (am_compose w (aq_comm w cz (cd_axis w hz)) cc zz) (cd_axis w hc)
  have tj := abc_slope_add w up vq uv (ad_right w (an_group w) ag av gv cv)
  exact ⟨within_trans w st tj,tj,within_trans w (count_square_bound w hc cc)
    (count_square_bound w hz zz)⟩

/-- Adding u to the difference gives v, and adding u again gives
    the sum. The same count witnesses both comparisons. -/
theorem abc_band_squeeze (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (ac : Smaller Q e o a c)
    (aa : am_mul Q e o a a x) (ax : am_mul Q e o a x u)
    (uv : IntrinsicSum Q u v t) (diff : IntrinsicSum Q u b v) :
    Within Q e o b t ∧ Within Q e o a c := by
  obtain ⟨g,hg,_,ag⟩ := ac
  have hu := count_mul w ha (count_mul w ha ha aa) ax
  have bv : Within Q e o b v := ⟨u,hu,an_swap w diff⟩
  exact ⟨within_trans w bv ⟨u,hu,an_swap w uv⟩,g,hg,ag⟩

#print axioms abc_band_room
#print axioms abc_band_squeeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
