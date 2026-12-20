import AbcFurther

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

/-- Read off the remaining factor on the larger pair, at every
    triple and exponent. Its own kth power can be tested against
    the same square. No multiplicity cap enters this statement. -/
def AbcPairResidualBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → ∃ d j, IntrinsicSum Q e e d ∧
    rpow_at Q e o d k j ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
    ∀ a b c n r m, AbcPoint Q e o a b c n r → AbcLargerPair Q e o a b c m →
      ∃ v h q u, am_mul Q e o r r v ∧ CountGCD Q e o m v h ∧
        rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ am_mul Q e o h q m ∧ rpow_at Q e o q k u ∧
        (∀ i t, rc_count Q e o i → am_mul Q e o v i t → (CountDvd Q e o m t ↔ CountDvd Q e o q i)) ∧
        (Within Q e o u v ↔ ∃ i t p, rc_count Q e o i ∧ (¬ SameRow Q i o) ∧
          am_mul Q e o v i t ∧ CountDvd Q e o m t ∧ rpow_at Q e o i k p ∧ Within Q e o p v) ∧
        (Within Q e o u v → ∀ x y z, AbcReading Q e o c r k j x y z → Within Q e o x z)

theorem abc_pair_residual_bound (w : rw_marked Q e o f M D P) : AbcPairResidualBound Q e o := by
  intro k hk
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,dk,hj,nj,_⟩ := abc_power w (rc_succ (count_one w) two) (roc_live w (count_one w) two) hk
  refine ⟨d,j,two,dk,hj,nj,?_⟩
  intro a b c n r m point pair
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨hm,nm,g,hg,ng,ga,gb,mg⟩ := abc_pair_factor w point pair
  obtain ⟨v,hv,rr⟩ := cd_mul w hr hr
  obtain ⟨h,q,_,gcd,_,hq,nq,_,hqm,_,_,test,_⟩ := abc_residual_data w hm nm hv
  obtain ⟨u,qk,_⟩ := abc_power w hq nq hk
  obtain ⟨t,ht,vq⟩ := cd_mul w hv hq
  have mt := (test q t hq vq).mpr (cd_self w hq)
  refine ⟨v,h,q,u,rr,gcd,hq,nq,hqm,qk,test,⟨fun uv => ⟨q,t,u,hq,nq,vq,mt,qk,uv⟩,?_⟩,?_⟩
  · rintro ⟨i,l,p,hi,ni,vi,ml,ik,pv⟩
    have qi := divisor_within w hq ni ((test i l hi vi).mp ml)
    exact within_trans w (abc_power_mono w hq hi qi qk ik) pv
  intro uv x y z read
  obtain ⟨A,ia⟩ := abc_image_exists w point.1 point.2.2.1
  obtain ⟨B,ib⟩ := abc_image_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  have hit := (abc_pair_gap w point ia ib ic hm hg ng mg ht).mpr mt
  exact abc_allowed_factor w point ia ib ic hr nr rr hq nq vq hg ng ga gb hit two dk qk uv read

#print axioms AbcPairResidualBound
#print axioms abc_pair_residual_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
