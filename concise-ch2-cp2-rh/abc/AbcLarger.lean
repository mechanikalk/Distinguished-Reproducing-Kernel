import AbcSecond
import AbcPairCube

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

/-- In either order, remove the smaller summand and retain the
    product of the two larger terms. -/
def AbcLargerPair (Q : X → X → Prop) (e o a b c m : X) : Prop :=
  (Within Q e o a b ∧ am_mul Q e o b c m) ∨ (Within Q e o b a ∧ am_mul Q e o a c m)

theorem abc_larger_pair (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) :
    ∃ m, AbcLargerPair Q e o a b c m := by
  obtain ⟨hc,_⟩ := abc_positive w point
  rcases abc_order w point.1 point.2.1 with le|⟨g,hg,_,bg⟩
  · obtain ⟨m,_,bc⟩ := cd_mul w point.2.1 hc
    exact ⟨m,.inl ⟨le,bc⟩⟩
  obtain ⟨m,_,ac⟩ := cd_mul w point.1 hc
  exact ⟨m,.inr ⟨⟨g,hg,bg⟩,ac⟩⟩

theorem abc_pair_factor (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (pair : AbcLargerPair Q e o a b c m) :
    rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
    ∃ g, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ Within Q e o g a ∧ Within Q e o g b ∧
      am_mul Q e o m g n := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,_,_,⟨t,ab,tc⟩,_⟩ := point
  have ct := aq_comm w tc (cd_axis w hc)
  rcases pair with ⟨le,bc⟩|⟨le,ac⟩
  · have ma := am_compose w (aq_comm w bc (cd_axis w hc)) (aq_comm w ab (cd_axis w hb)) ct
    exact ⟨count_mul w hb hc bc,aq_live w bc nb nc,a,ha,na,abc_within_self w a,le,ma⟩
  have mb := am_compose w (aq_comm w ac (cd_axis w hc)) ab ct
  exact ⟨count_mul w ha hc ac,aq_live w ac na nc,b,hb,nb,le,abc_within_self w b,mb⟩

/-- Test the smaller summand as a gap. The product of the
    larger pair supplies exactly the remaining divisibility test. -/
theorem abc_pair_gap (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hm : rc_count Q e o m) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (mg : am_mul Q e o m g n) (hv : rc_count Q e o v) :
    AbcAccept Q e o a b A B C v g ↔ CountDvd Q e o m v := by
  obtain ⟨z,_,vg⟩ := cd_mul w hv hg
  refine (abc_accept_iff w point ia ib ic hv hg vg).trans ?_
  exact ⟨fun nz => abc_dvd_cancel w ng (aq_comm w mg (cd_axis w hg))
    (aq_comm w vg (cd_axis w hg)) nz hm,fun mv => abc_dvd_product w mv (cd_self w hg) mg vg⟩

/-- For every multiplier which eventually accepts the unit gap,
    failure to accept small gaps at its second step forces a prime
    cube in the larger pair. There is no cap on the smaller term. -/
theorem abc_larger_cube (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (pair : AbcLargerPair Q e o a b c m)
    (hs : rc_count Q e o s) (reach : AbcReaches Q e o a b A B C s)
    (ss : am_mul Q e o s s v) (outside : AbcGapOutside Q e o a b A B C v)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) :
    ∃ p j z, CountPrime Q e o p ∧ CountMultiplicity Q e o p m j ∧
      Within Q e o t j ∧ rpow_at Q e o p t z ∧ CountDvd Q e o z m := by
  obtain ⟨hm,nm,g,hg,ng,ga,gb,mg⟩ := abc_pair_factor w point pair
  have rad := point.2.2.2.2.2.2.2
  have rs := (abc_reaches_iff w point ia ib ic hs).mp reach
  obtain ⟨x,_,rr⟩ := cd_mul w rad.1 rad.1
  refine abc_pair_cube w hm nm ⟨g,hg,mg⟩ rad two three rr ?_
  intro mx
  have mv := cd_trans w mx (abc_dvd_product w rs rs rr ss)
  have hit := (abc_pair_gap w point ia ib ic hm hg ng mg (count_mul w hs hs ss)).mpr mv
  exact (outside g hg ng hit).elim (fun ag => read_no_back w ag ga) (fun bg => read_no_back w bg gb)

#print axioms AbcLargerPair
#print axioms abc_larger_pair
#print axioms abc_pair_factor
#print axioms abc_pair_gap
#print axioms abc_larger_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
