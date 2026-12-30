import AbcRightLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l n r : X}

/-- A prime common to b and a+c divides their difference 2a.
    The oddness of b excludes two, and coprimality excludes a. -/
theorem abc_fresh_leg (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) (plus : IntrinsicSum Q a c l) :
    CountCoprime Q e o n l := by
  obtain ⟨hc,_,_,nn,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,cop,sum,⟨_,ab,tc⟩,_⟩ := point
  have ac := (abc_support_coprime w ha hb sum cop).1
  obtain ⟨al,cl⟩ := abc_support_coprime w ha hc plus ac
  intro h hh hn hl
  rcases hs_row_cases w h e with he|ne
  · exact he
  have nh : ¬ SameRow Q h o := by
    obtain ⟨_,_,mul⟩ := hn
    exact fun ho => nn ((am_zero w mul).mpr (.inl ho))
  obtain ⟨p,hp,ph⟩ := count_prime_factor w hh nh ne
  have pl := cd_trans w ph hl
  rcases (abc_support_product w ha hb hc ab tc hp).mp (cd_trans w ph hn) with pa|pb|pc
  · exact (hp.2.2.1 (al p hp.1 pa pl)).elim
  · have pd := abc_leg_two_prime w two
    obtain ⟨u,hu,da⟩ := cd_mul w pd.1 ha
    have bu := az_rotate w (an_swap w sum) ((ri_double w two).mp da) (an_swap w plus)
    have pu := cd_diff w hp.1 hu pb pl bu
    rcases count_euclid w hp pd.1 ha da pu with hit|pa
    · exact (odd (cd_move w pb (am_rev (abc_prime_equal w pd hp hit)) am_refl)).elim
    exact (hp.2.2.1 (cop p hp.1 pa pb)).elim
  exact (hp.2.2.1 (cl p hp.1 pc pl)).elim

#print axioms abc_fresh_leg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
