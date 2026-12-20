import AbcLarger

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

variable {A B C : X → Prop}

/-- The multiplier is constructed before the triple. Only the
    product of the larger two terms is tested for a third visit. -/
def AbcPairUniform (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → ∃ d j, IntrinsicSum Q e e d ∧
    rpow_at Q e o d k j ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
    ∀ a b c n r m, AbcPoint Q e o a b c n r → AbcLargerPair Q e o a b c m → AbcCap Q e o m d →
      (∀ u v t, am_mul Q e o c c u → am_mul Q e o r r v → am_mul Q e o d v t → Within Q e o u t) ∧
      ∀ x y z, AbcReading Q e o c r k j x y z → Within Q e o x z

theorem abc_pair_uniform (w : rw_marked Q e o f M D P) : AbcPairUniform Q e o := by
  intro k hk
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,dk,hj,nj,_⟩ := abc_power w (rc_succ (count_one w) two) (roc_live w (count_one w) two) hk
  refine ⟨d,j,two,dk,hj,nj,?_⟩
  intro a b c n r m point pair cap
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨A,ia⟩ := abc_image_exists w point.1 point.2.2.1
  obtain ⟨B,ib⟩ := abc_image_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  obtain ⟨hm,nm,g,hg,ng,ga,gb,mg⟩ := abc_pair_factor w point pair
  have all : ∀ v, am_mul Q e o r r v → AbcAccept Q e o a b A B C v g := by
    intro v rr
    have mv := abc_pair_square w hm nm ⟨g,hg,mg⟩ point.2.2.2.2.2.2.2 two rr cap
    exact (abc_pair_gap w point ia ib ic hm hg ng mg (count_mul w hr hr rr)).mpr mv
  obtain ⟨v,_,rr⟩ := cd_mul w hr hr
  constructor
  · intro u x t cc rx dt
    exact (abc_second_bound w point ia ib ic hr nr rx hg ng ga gb (all x rx) two).1 u t cc dt
  intro x y z read
  exact (abc_second_bound w point ia ib ic hr nr rr hg ng ga gb (all v rr) two).2 k j x y z dk read

/-- The excluded-gap condition really occurs at arbitrarily large
    heights. This does not assert an exception at any fixed exponent. -/
theorem abc_outside_unbounded (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) :
    ∃ b c n r v, AbcPoint Q e o e b c n r ∧ Smaller Q e o k c ∧ am_mul Q e o r r v ∧
      ∀ A B C, AbcImage Q e o e A → AbcImage Q e o b B → AbcImage Q e o c C →
        AbcReaches Q e o e b A B C r ∧ AbcGapOutside Q e o e b A B C v := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,kt⟩ := plus k d
  have hd := rc_succ (count_one w) two
  have ht := count_add w hk hd kt
  obtain ⟨b,c,n,r,z,point,tr,zc⟩ := abc_linear_fails w ht
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have nt : ¬ SameRow Q t o := fun to' => roc_live w (count_one w) two
    (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl to').mp kt)).2
  have tz := divisor_within w ht (aq_live w tr nt nr)
    (show CountDvd Q e o t z from ⟨r,hr,tr⟩)
  have kz := within_trans w (show Within Q e o k t from ⟨d,hd,kt⟩) tz
  have kc := (abc_order w hc hk).resolve_left (fun ck => read_no_back w zc (within_trans w ck kz))
  obtain ⟨v,hv,rr⟩ := cd_mul w hr hr
  obtain ⟨j,_,dr⟩ := cd_mul w hd hr
  have jz := abc_mul_mono w hd hr ⟨k,hk,an_swap w kt⟩ (abc_within_self w r) dr tr
  refine ⟨b,c,n,r,v,point,kc,rr,?_⟩
  intro A B C ia ib ic
  refine ⟨(abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr),?_⟩
  intro g hg ng hit
  rcases abc_order w hg point.1 with ga|ag
  · rcases abc_order w hg point.2.1 with gb|bg
    · obtain ⟨x,_,vg⟩ := cd_mul w hv hg
      have div := (abc_accept_iff w point ia ib ic hv hg vg).mp hit
      have cj := abc_gap_size w point hr nr hg ng ga gb rr vg div two dr
      exact (read_no_back w zc (within_trans w cj jz)).elim
    exact .inr bg
  exact .inl ag

#print axioms AbcPairUniform
#print axioms abc_pair_uniform
#print axioms abc_outside_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
