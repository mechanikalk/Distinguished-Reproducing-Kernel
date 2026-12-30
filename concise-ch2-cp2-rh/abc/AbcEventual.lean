import AbcPack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m r j l x : X}

/-- Each prime step increases the length by one and increases each
    individual multiplicity by at most one. -/
theorem abc_length_cap (w : rw_marked Q e o f M D P)
    (len : CountLength Q e o n l) : AbcCap Q e o n l := by
  refine tally_induct w len (AbcCap Q e o) ?_ ?_
  · intro a j ae jo p i _ ti
    have ij := am_trans (tally_unit w ti ae) (am_rev jo)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ij⟩
  intro p a b i k s hp ke ta ih pa ik q t hq tt
  obtain ⟨u,v,tu,hit,uv⟩ := tally_strip w (hit_weight w q) tt hp (tally_input w ta).1 pa
  obtain ⟨d,hd,ud⟩ := ih q u hq tu
  rcases hit with ⟨_,ve⟩|⟨_,vo⟩
  · have iv := (ag_rows w am_refl (am_trans ke (am_rev ve)) am_refl).mp ik
    exact ⟨d,hd,an_swap w (az_rotate w (an_swap w ud) uv iv)⟩
  have ut := (rc_add_zero w vo).mp uv
  have ti : Within Q e o t i := ⟨d,hd,(ag_rows w ut am_refl am_refl).mp ud⟩
  exact within_trans w ti ⟨e,count_one w,(ag_rows w am_refl ke am_refl).mp ik⟩

theorem abc_eventual_forward (w : rw_marked Q e o f M D P)
    (rad : AbcRadical Q e o n r) (hm : rc_count Q e o m)
    (mj : rpow_at Q e o m j x) (nx : CountDvd Q e o n x) : CountDvd Q e o r m := by
  refine (rad.2 m hm).mpr ?_
  intro p hp np cover pn
  exact abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hm mj (cd_trans w pn nx)

/-- The length of n works simultaneously for all bases. At every
    exponent from that length onward, the inverse image of the
    multiples of n consists exactly of the multiples of its radical. -/
theorem abc_eventual_bound (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r) :
    ∃ l, CountLength Q e o n l ∧ rc_count Q e o l ∧ AbcCap Q e o n l ∧
      ∀ m j x, rc_count Q e o m → Within Q e o l j → rpow_at Q e o m j x →
        (CountDvd Q e o n x ↔ CountDvd Q e o r m) := by
  obtain ⟨l,len⟩ := tally_exists w (length_weight w) hn nn
  have cap := abc_length_cap w len
  refine ⟨l,len,tally_output w (length_weight w) len,cap,?_⟩
  intro m j x hm lj mj
  refine ⟨abc_eventual_forward w rad hm mj,?_⟩
  intro rm
  obtain ⟨y,_,rj,_⟩ := rpow_total w (cd_axis w rad.1) (rpow_count mj)
  have ny := (abc_cap_iff w hn nn rad rj).mp
    (fun p i hp ti => within_trans w (cap p i hp ti) lj)
  exact cd_trans w ny (abc_dvd_power w rm rj mj)

theorem abc_eventual_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (hm : rc_count Q e o m) :
    (∃ j x, rpow_at Q e o m j x ∧ CountDvd Q e o n x) ↔ CountDvd Q e o r m := by
  constructor
  · rintro ⟨j,x,mj,nx⟩
    exact abc_eventual_forward w rad hm mj nx
  intro rm
  obtain ⟨l,_,hl,_,all⟩ := abc_eventual_bound w hn nn rad
  obtain ⟨x,_,ml,_⟩ := rpow_total w (cd_axis w hm) hl
  exact ⟨l,x,ml,(all m l x hm (abc_within_self w l) ml).mpr rm⟩

#print axioms abc_length_cap
#print axioms abc_eventual_forward
#print axioms abc_eventual_bound
#print axioms abc_eventual_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
