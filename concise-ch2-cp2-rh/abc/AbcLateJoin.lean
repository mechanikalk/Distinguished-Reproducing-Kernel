import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b : X}

/-- Split the two tests into coprime divisors of the original counts.
    Their product covers both tests and every prime power in the product
    already occurs in one of the two counts. -/
theorem abc_late_join (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧
      CountDvd Q e o a c ∧ CountDvd Q e o b c ∧
      ∀ p s y, CountPrime Q e o p → rpow_at Q e o p s y → CountDvd Q e o y c →
        CountDvd Q e o y a ∨ CountDvd Q e o y b := by
  obtain ⟨u,v,c,hu,hv,ua,vb,cop,uv,ac,bc⟩ := abc_return_split w ha hb na nb
  have nu : ¬ SameRow Q u o := by
    obtain ⟨_,_,uk⟩ := ua
    exact fun uo => na ((am_zero w uk).mpr (.inl uo))
  have nv : ¬ SameRow Q v o := by
    obtain ⟨_,_,vk⟩ := vb
    exact fun vo => nb ((am_zero w vk).mpr (.inl vo))
  refine ⟨c,count_mul w hu hv uv,aq_live w uv nu nv,ac,bc,?_⟩
  intro p s y hp ps yc
  rcases (abc_direct_join w hu nu hv nv uv cop hp ps).mp yc with yu|yv
  · exact .inl (cd_trans w yu ua)
  exact .inr (cd_trans w yv vb)

#print axioms abc_late_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
