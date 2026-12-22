import AbcDirectReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d H N : X}

/-- A prime beyond H misses every positive modulus through H and is
    coprime to the chosen power of two. One simultaneous return at
    all these moduli supplies a square with the prescribed gap. -/
theorem abc_direct_period (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hH : rc_count Q e o H) (dH : Within Q e o d H)
    (hN : rc_count Q e o N) :
    ∃ p R j q K F, CountPrime Q e o p ∧ am_mul Q e o d p K ∧ am_mul Q e o N K F ∧
      rc_count Q e o R ∧ Within Q e o F R ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      IntrinsicSum Q e j q ∧ CountDvd Q e o R j ∧ AbcFoldPair Q e o H d e q ∧
      (∀ i, CountPrime Q e o i → CountDvd Q e o i R → CountDvd Q e o i d) ∧
      (∀ i, CountPrime Q e o i → CountDvd Q e o i q → CountDvd Q e o i p) := by
  have pd := abc_leg_two_prime w two
  obtain ⟨p,hp,Hp⟩ := count_primes_unbounded w hH
  obtain ⟨K,hK,dp⟩ := cd_mul w pd.1 hp.1
  obtain ⟨F,hF,NK⟩ := cd_mul w hN hK
  obtain ⟨R,dR,hR,nR,_⟩ := abc_power w pd.1 pd.2.1 hF
  have FR := abc_prime_power_high w pd hF dR
  have avoid : ∀ i, (¬ CountDvd Q e o p i) → CountCoprime Q e o i p := by
    rintro i miss a ha ai ⟨k,hk,ak⟩
    rcases hp.2.2.2 a k ha hk ak with ae|ke
    · exact ae
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ak am_refl (am_rev ke)
    exact (miss (cd_move w ai ap am_refl)).elim
  have pR : ¬ CountDvd Q e o p R := fun hit =>
    read_no_back w Hp (within_trans w (divisor_within w hp.1 pd.2.1
      (abc_prime_of_power w hp pd.1 dR hit)) dH)
  obtain ⟨M',HR⟩ := (an_group w).reversible.toProbeSum.total H R
  obtain ⟨t,ht,nt,period,_⟩ := abc_fold_minimum w (count_add w hH hR HR)
  obtain ⟨v,pt,hv,nv,_⟩ := abc_power w hp.1 hp.2.1 ht
  obtain ⟨q,hq,vv⟩ := cd_mul w hv hv
  have nq := aq_live w vv nv nv
  have vd := rpow_succ (rpow_one w (cd_axis w hv)) two vv
  have ee := rpow_succ (rpow_one w (cd_axis w (count_one w))) two am_one_left
  have ve := period R p v hR nR ⟨H,hH,an_swap w HR⟩ hp.1 (avoid R pR) pt
  have qe := abc_fold_modpow w hR nR ve vd ee
  obtain ⟨j,hj,je⟩ := (rc_cases hq).resolve_left nq
  have ej := an_swap w je
  have Rj := residue_gap_dvd w hR hj ej (residue_symm qe)
  have nj : ¬ SameRow Q j o := by
    intro jo
    have eq := (rc_add_zero w jo).mp ej
    have pq : CountDvd Q e o p q := cd_trans w (abc_fold_divides w hp.1 nt pt) ⟨v,hv,vv⟩
    obtain ⟨k,hk,pk⟩ := cd_move w pq am_refl (am_rev eq)
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  refine ⟨p,R,j,q,K,F,hp,dp,NK,hR,FR,hj,nj,ej,Rj,⟨e,v,count_one w,hv,ee,vd,?_⟩,?_,?_⟩
  · intro i hi ni iH
    have pi : ¬ CountDvd Q e o p i := fun hit =>
      read_no_back w Hp (within_trans w (divisor_within w hp.1 ni hit) iH)
    have im := within_trans w iH (show Within Q e o H M' from ⟨R,hR,HR⟩)
    exact ⟨residue_refl w (count_one w) hi ni,period i p v hi ni im hp.1 (avoid i pi) pt⟩
  · exact fun i hi iR => abc_prime_of_power w hi pd.1 dR iR
  exact fun i hi iq => abc_prime_of_power w hi hp.1 pt (abc_prime_of_power w hi hv vd iq)

#print axioms abc_direct_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
