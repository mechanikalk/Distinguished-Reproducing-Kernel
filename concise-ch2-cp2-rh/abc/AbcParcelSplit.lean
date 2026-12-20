import AbcSmoothLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p a s B : X}

/-- The base-p digits of B select the same first power above B for
    every input. Either the entire p-part fits below or at B and its
    removal drops p from the support, or that fixed power divides x. -/
theorem abc_parcel_split (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (pa : am_mul Q e o p a s)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) :
    ∃ D, rc_count Q e o D ∧ Smaller Q e o B D ∧ ∀ x, AbcSmooth Q e o s x →
      (∃ u z, rc_count Q e o u ∧ Within Q e o u B ∧ am_mul Q e o u z x ∧ AbcSmooth Q e o a z) ∨
      (∃ z, am_mul Q e o D z x ∧ AbcSmooth Q e o s z) := by
  have ep := abc_occurrence_growth w hp (rpow_one w (cd_axis w hp.1))
  obtain ⟨i,digits⟩ := abc_digits_exists w hp.1 ep hB nB
  obtain ⟨_,b,d,pi',pb,bB,Bd⟩ := abc_digits_range w hp.1 ep digits
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  have pj := rpow_succ pi' ij pb
  have hd := abc_power_count w hp.1 pj
  refine ⟨d,hd,Bd,?_⟩
  intro x hit
  obtain ⟨l,len⟩ := tally_exists w (length_weight w) hit.1 hit.2.1
  obtain ⟨m,lm⟩ := plus l e
  obtain ⟨v,u,z,_,_,pv,uz,az,_⟩ := abc_smooth_strip w hp ha pa lm hit (abc_length_cap w len)
  have hu := abc_power_count w hp.1 pv
  rcases abc_order w hu hB with uB|Bu
  · exact .inl ⟨u,z,hu,uB,uz,az⟩
  have bu := abc_smooth_above w (abc_power_count w hp.1 pi') hu bB Bu
  have iv := (abc_index_strict w hp.1 ep pi' pv).mpr bu
  obtain ⟨g,hg,jg⟩ := abc_occurrence_succ w iv ij
  obtain ⟨t,pg,ht,_⟩ := abc_power w hp.1 hp.2.1 hg
  have du : CountDvd Q e o d u := ⟨t,ht,(rpow_add_iff w pj pg jg).mp pv⟩
  obtain ⟨y,hy,dy⟩ := cd_trans w du ⟨z,az.1,uz⟩
  have yx : CountDvd Q e o y x := ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩
  exact .inr ⟨y,dy,hy,fun yo => hit.2.1 ((am_zero w dy).mpr (.inr yo)),
    fun q hq qy => hit.2.2 q hq (cd_trans w qy yx)⟩

#print axioms abc_parcel_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
