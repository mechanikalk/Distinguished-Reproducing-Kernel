import AbcBandGcd
import AbcBandLimit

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

variable {B : X}

/-- Fix B and the exponent at the cube height before choosing a
    summand. A single hit then gives the radical by one gcd. -/
theorem abc_band_reading (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (base : AbcFoldBase Q e o m B)
    (clock : AbcWindow Q e o c t) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (sum : IntrinsicSum Q a b c)
    (ab : am_mul Q e o a b u) (uc : am_mul Q e o u c n) :
    AbcWindowHit Q e o t a b c B ↔
      ∃ r, AbcPoint Q e o a b c n r ∧ CountGCD Q e o B n r ∧
        (∀ g, CountGCD Q e o B n g → SameRow Q r g) ∧
        ∀ s, rc_count Q e o s → (AbcWindowHit Q e o t a b c s ↔ CountDvd Q e o r s) := by
  have hit := abc_window_hit w clock ha hb na nb sum (abc_within_self w c) base.1
  constructor
  · intro pass
    obtain ⟨N,_,old,_⟩ := hit.mp pass
    have hn := count_mul w (count_mul w ha hb ab) (count_add w ha hb sum) uc
    have nn := aq_live w uc (aq_live w ab na nb) (abc_add_live w ha hb na sum)
    obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
    have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,old.2.2.2.2.1,sum,⟨u,ab,uc⟩,rad⟩
    have all := (abc_window_first w clock point (abc_within_self w c)).2
    have gcd := abc_band_gcd w hm base hn nn rad ((all B base.1).mp pass)
    exact ⟨r,point,gcd,fun _ gg => cd_antisymm w (count_greatest w gg rad.1 gcd.2.1 gcd.2.2.1)
      (count_greatest w gcd gg.1 gg.2.1 gg.2.2.1),all⟩
  rintro ⟨r,point,gcd,_⟩
  exact hit.mpr ⟨n,r,point,gcd.2.1⟩

theorem abc_band_hit (w : rw_marked Q e o f M D P)
    (band : AbcBand Q e o m c n) (cut : AbcFoldPrefix Q e o m B)
    (clock : AbcWindow Q e o c t) (point : AbcPoint Q e o a b c n r) :
    AbcWindowHit Q e o t a b c B := by
  refine ((abc_window_first w clock point (abc_within_self w c)).2 B cut.1).mpr
    ((point.2.2.2.2.2.2.2.2 B cut.1).mpr ?_)
  intro p hp np cover pn
  have prime := (count_image_prime w hp np).mpr cover
  exact (cut.2.2 p prime).mpr (band.2.2 p prime pn)

#print axioms abc_band_reading
#print axioms abc_band_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
