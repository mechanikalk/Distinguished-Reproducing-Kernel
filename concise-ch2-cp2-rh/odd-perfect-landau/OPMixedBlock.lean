import OPMixedFinish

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

/-- The mixed square forces a pure block of the same length.
    Its full sum is r and the rest has a return modulo r². -/
theorem op_mixed_block (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q t u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o t q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o t x)
    (miss : ¬ CongruentCount Q e o r q e) (odd : ¬ CountDvd Q e o d x)
    (qq : am_mul Q e o q q y) (scan : DivisorRead Q e o y l n) (rn : CountDvd Q e o r n)
    (rule : ∀ z, CountPrime Q e o z → CountDvd Q e o z x →
      ((¬ SameRow Q z t) ∨ ∃ g, am_mul Q e o z z g ∧ CountDvd Q e o g x) →
      ∃ j b i, rpow_at Q e o r j b ∧ IntrinsicSum Q r b i ∧ CongruentCount Q e o z i d) :
    ∃ z g i b m, CountPrime Q e o z ∧ (¬ CountDvd Q e o d z) ∧ am_mul Q e o z z g ∧
      DivisorRead Q e o g i b ∧ SameRow Q b r ∧ rc_count Q e o m ∧ am_mul Q e o g m x ∧
      OPFreePeriod Q e o r p m ∧
      ((¬ SameRow Q z t) → CountDvd Q e o t m ∧ OPFreePeriod Q e o r p t) := by
  have ht := count_prime_three w two three
  obtain ⟨f',_,tt⟩ := cd_mul w ht.1 ht.1
  have big := op_third_large w two three tt hr rd pow read sa tx odd hq qq scan rn
  obtain ⟨z,hz,zx,tz⟩ := op_repeat_third w two three hr rd pow read sa hq qt qe tq xv tx miss
  obtain ⟨j,g,h,i,b,i',s',tj,zj,gh,_,power,base,_,bs⟩ := op_split_read w hz read
  have full := rpow_move w zj am_refl (tally_unique w (hit_weight w z) tj tz) am_refl
  have zz := (rpow_step w (rpow_one w (cd_axis w hz.1)) two).mp full
  have gx : CountDvd Q e o g x := ⟨h,(count_read_counts w base.2).1,gh⟩
  obtain ⟨j',c',l',rj,rc',ld⟩ := rule z hz zx (.inr ⟨g,zz,gx⟩)
  have ba := cd_trans w (show CountDvd Q e o b s from
    ⟨s',(count_read_counts w base.2).2.2,bs⟩) sa
  obtain ⟨a',ra⟩ := op_repeated_power w hr pow (count_read_counts w power.2).2.2 ba
  have br := op_third_carry w two three tt hr big hz zz power ra rj rc' ld
  obtain ⟨m,hm,gm,free,div⟩ := op_mixed_rest w two three hr rd pow rr read sa hq qt qe
    tq xv tx odd (fun z hz zx diff => rule z hz zx (.inl diff)) hz zx tz full power br
  refine ⟨z,g,i,b,m,hz,fun dz => odd (cd_trans w dz zx),zz,power,br,hm,gm,free,?_⟩
  intro diff
  have miss := op_distinct_free w hz ht diff
  have tg : ¬ CountDvd Q e o t g := fun hit =>
    (count_euclid w ht hz.1 hz.1 zz hit).elim miss miss
  have tm := (count_euclid w ht (count_mul w hz.1 hz.1 zz) hm gm tx).resolve_left tg
  exact ⟨tm,div tm⟩

#print axioms op_mixed_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
