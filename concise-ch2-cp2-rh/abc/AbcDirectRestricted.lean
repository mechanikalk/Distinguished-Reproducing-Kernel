import AbcDirectRare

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

variable {H B N I : X}

/-- Recover the full radical estimate for each trial before removing
    the small primes. The coefficient N^(k+1) covers both ranges. -/
theorem abc_direct_restore (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dH : Within Q e o d H)
    (hl : rc_count Q e o l) (kl : IntrinsicSum Q k e l)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (Nl : rpow_at Q e o N l I) (test : AbcDirectRareAt Q e o d H k N)
    (point : AbcPoint Q e o i j q m s) (pair : AbcFoldPair Q e o H d i q) :
    AbcEstimate Q e o q s k I := by
  obtain ⟨hq,_,_,_,hs,ns,_⟩ := abc_positive w point
  obtain ⟨A,hA,Ns⟩ := cd_mul w hN hs
  rcases abc_order w hq hA with low|high
  · exact abc_direct_low w hq hs ns hN nN kl Nl Ns low
  have unit := abc_direct_trial_high w two dH point pair hl hN Ns high kl test
  have hI := abc_power_count w hN Nl
  have eI := divisor_within w (count_one w) (abc_power_live w hN nN Nl) ⟨I,hI,am_one_left⟩
  exact abc_fold_enlarge w hs hs (abc_within_self w s) (count_one w) eI unit

theorem abc_direct_trials (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hH : rc_count Q e o H) (dH : Within Q e o d H)
    (base : AbcFoldBase Q e o H B) (cut : AbcFoldPrefix Q e o H B)
    (rare : AbcDirectRare Q e o d H) : AbcFoldQuestion Q e o H d := by
  intro k hk nk
  obtain ⟨N,hN,nN,test⟩ := rare k hk nk
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have hl := rc_succ hk kl
  obtain ⟨I,Nl,hI,nI,_⟩ := abc_power w hN nN hl
  obtain ⟨F,Bl,hF,nF,_⟩ := abc_power w cut.1 cut.2.1 hl
  obtain ⟨J,hJ,IF⟩ := cd_mul w hI hF
  refine ⟨J,hJ,aq_live w IF nI nF,?_⟩
  intro i j q m t trial
  obtain ⟨s,point⟩ := abc_fold_trial w trial
  obtain ⟨_,_,_,_,_,_,_,pair,rough⟩ := trial
  have Bt := abc_fold_exact w hH base cut point pair rough
  exact abc_estimate_scale w cut.1 rough.1 hI kl Bt Bl IF
    (abc_direct_restore w two dH hl kl hN nN Nl test point pair)

/-- The restricted question suffices separately at every cutoff
    containing two. No estimate for the exceptional range is assumed. -/
theorem abc_direct_restricted (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hH : rc_count Q e o H) (dH : Within Q e o d H) :
    AbcUniform Q e o ↔ AbcDirectRare Q e o d H := by
  refine ⟨abc_direct_restrict w two,?_⟩
  intro rare
  obtain ⟨B,base,cut,_⟩ := abc_fold_base w hH
  obtain ⟨t,ht,nt,per,_⟩ := abc_fold_minimum w hH
  have hd := abc_leg_two_prime w two
  exact (abc_fold_iff w hH base cut ht nt per hd.1 hd.2.1).mpr
    (abc_direct_trials w two hH dH base cut rare)

#print axioms abc_direct_restore
#print axioms abc_direct_trials
#print axioms abc_direct_restricted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
