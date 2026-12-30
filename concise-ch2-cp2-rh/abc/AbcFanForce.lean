import AbcFanStart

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

variable {F H T A B K : X}

/-- The original gap is between two coprime squares. -/
def AbcFanGap (Q : X → X → Prop) (e o p r u : X) : Prop :=
  ∃ b z, (∃ y, rc_count Q e o y ∧ am_mul Q e o y y b) ∧
    (∃ y, rc_count Q e o y ∧ am_mul Q e o y y z) ∧
    CountCoprime Q e o r b ∧ IntrinsicSum Q r b z ∧ rpow_at Q e o z p u

/-- All lifts lie among selected squares in [u, 4^p u].
    The original height divides the parameter r and hence each
    first summand in the new family. -/
def AbcFanFamily (Q : X → X → Prop) (e o d F p j c : X) : Prop :=
  ∃ r l m u v A, rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ CountDvd Q e o c r ∧
    CountDvd Q e o F r ∧ AbcFanGap Q e o p r u ∧ am_mul Q e o p r l ∧ am_mul Q e o p l m ∧
    rc_count Q e o u ∧ Within Q e o c u ∧ rpow_at Q e o F p A ∧ am_mul Q e o A u v ∧
    AbcFanCover Q e o d j l m u v

theorem abc_fan_family (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (kl : IntrinsicSum Q k e h) (hk : IntrinsicSum Q h k K)
    (run : AbcFanRun Q e o d F p K j) (hit : AbcEarlyHeight Q e o k c) :
    AbcFanFamily Q e o d F p j c := by
  obtain ⟨r,b,z,cr,Fr,cz,first,sq,bb⟩ := abc_fan_start w two four kl hk hit
  have copy := first
  obtain ⟨_,_,_,point,_⟩ := copy
  obtain ⟨hz,nz,_⟩ := abc_positive w point
  have pd := abc_leg_two_prime w two
  have hF := count_mul w pd.1 pd.1 four
  have nF := aq_live w four pd.2.1 pd.2.1
  have oe : ¬ CountDvd Q e o d e := fun ⟨i,hi,di⟩ =>
    pd.2.2.1 (factor_one w pd.1 hi di).1
  obtain ⟨l,hl,pr⟩ := cd_mul w hp point.1
  obtain ⟨m,_,pl⟩ := cd_mul w hp hl
  obtain ⟨H,hH,Fz⟩ := cd_mul w hF hz
  obtain ⟨u,zu,hu,nu,_⟩ := abc_power w hz nz hp
  obtain ⟨v,Hv,_⟩ := abc_power w hH (aq_live w Fz nF nz) hp
  obtain ⟨A,FA,_⟩ := abc_power w hF nF hp
  have cu := within_trans w cz (divisor_within w hz nu (abc_fold_divides w hz np zu))
  exact ⟨r,l,m,u,v,A,point.1,point.2.2.1,cr,Fr,
    ⟨b,z,bb,sq,point.2.2.2.2.1,point.2.2.2.2.2.1,zu⟩,pr,pl,hu,cu,FA,
    (rpow_product w Fz FA zu).mp Hv,
    run r b z r e H l m u v first sq point.1 point.2.2.1 Fr (count_one w) oe
      (am_one_right w (cd_axis w point.1)) hH (abc_fan_room w two four hz Fz) pr pl zu Hv⟩

/-- The index is fixed independently of all source heights.
    Raising it further preserves the entire family. -/
theorem abc_fan_force (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (dt : rpow_at Q e o d t p) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l b) :
    ∃ j i, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧ am_mul Q e o p b i ∧
      ∀ J, rc_count Q e o J → Within Q e o j J →
        ∀ c, AbcEarlyHeight Q e o k c → AbcFanFamily Q e o d F p J c := by
  have pd := abc_leg_two_prime w two
  have hp := abc_power_count w pd.1 dt
  have np := abc_power_live w pd.1 pd.2.1 dt
  have hl := rc_succ hk kl
  obtain ⟨K,lk⟩ := (an_group w).reversible.toProbeSum.total l k
  obtain ⟨j,i,hj,nj,ji,pb,run⟩ := abc_fan_power w two four dt K b
    (count_add w hl hk lk) (abc_add_live w hk hl nk (an_swap w lk)) (abc_fan_next w kl lk ll)
  refine ⟨j,i,hj,nj,ji,pb,?_⟩
  intro J hJ jJ c hit
  obtain ⟨r,L,m,u,v,A,hr,nr,cr,Fr,gap,pr,pl,hu,cu,FA,Av,cover⟩ :=
    abc_fan_family w two four hp np kl lk run hit
  exact ⟨r,L,m,u,v,A,hr,nr,cr,Fr,gap,pr,pl,hu,cu,FA,Av,abc_fan_promote w hJ jJ cover⟩

#print axioms AbcFanGap
#print axioms AbcFanFamily
#print axioms abc_fan_family
#print axioms abc_fan_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
