import OPContributes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The first square reading supplies exactly one three. Nine divides
    the perfect sum, so a different prime in the complementary factor
    supplies the remaining three. -/
theorem op_second_contributor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (profile : OPShortPowers Q e o n d t q) (first : OPContributor Q e o n t q p) :
    ∃ b, OPContributor Q e o n t q b ∧ ¬ SameRow Q p b := by
  obtain ⟨hp,pn,pq,pe⟩ := first
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 (rc_succ (count_one w) two)
    (roc_live w (count_one w) two) ⟨e,count_one w,am_one_live w,three⟩
  obtain ⟨k,a,m,h,r,j,u,tk,pow,am,free,power,base,_,ru⟩ := op_split_read w hp read
  have kd := tally_unique w (hit_weight w p) tk (profile.2.2.2.2 p hp pn pq)
  have ke := (ag_rows w (am_rev kd) am_refl am_refl).mp three
  obtain ⟨v,hv,tv,miss⟩ := op_length_cofactor w two hp ht td pe pow power ke
  obtain ⟨g,_,tt⟩ := cd_mul w ht.1 ht.1
  have square := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have gn := (multiplicity_power_test w ht profile.2.2.2.1 square).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have hu := (count_read_counts w base.2).2.2
  obtain ⟨x,_,vu⟩ := cd_mul w hv hu
  have tx := op_reassociate w tv vu ru
  have div := op_unscale w ht.2.1 ht.1 tt tx (cd_add w gn gn perfect)
  have tu := (count_euclid w ht hv hu vu div).resolve_left miss
  obtain ⟨b,i,y,l,z,hb,bm,_,ti,by',last,tz⟩ := op_donor w base ht tu
  have pb : ¬ SameRow Q p b := fun eq => free (cd_move w bm (am_rev eq) am_refl)
  have mn : CountDvd Q e o m n := ⟨a,(count_read_counts w power.2).1,
    aq_comm w am (cd_axis w (count_read_counts w base.2).1)⟩
  have supply : OPSupply Q e o m b t := ⟨i,y,l,z,hb,ti,by',last,tz⟩
  have bt := op_supply_lift w hp pow am supply pb
  exact ⟨b,op_contributor_of_supply w two three profile hb (cd_trans w bm mn) bt,pb⟩

#print axioms op_second_contributor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
