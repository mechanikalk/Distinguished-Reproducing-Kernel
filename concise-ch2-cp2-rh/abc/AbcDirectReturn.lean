import AbcDirectTest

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

variable {H N T U V B : X}

/-- For every positive multiplier the proposed comparison implies
    the unit estimate on the starting sum. -/
theorem abc_direct_back (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hT : rc_count Q e o T)
    (nT : ¬ SameRow Q T o) (kl : IntrinsicSum Q k e l) (hl : rc_count Q e o l)
    (check : AbcDirectCheck Q e o c r l T) :
    AbcEstimate Q e o c r k e := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨V,hV,cT⟩ := cd_mul w hc hT
  have nV := aq_live w cT nc nT
  obtain ⟨W,_,rV⟩ := cd_mul w hr hV
  obtain ⟨A,_,mul⟩ := cd_mul w hr hc
  obtain ⟨F,Vl,_⟩ := abc_power w hV nV hl
  obtain ⟨G,rl,hG,_⟩ := abc_power w hr nr hl
  obtain ⟨Y,_,Gc⟩ := cd_mul w hG hc
  have cV := divisor_within w hc nV ⟨T,hT,cT⟩
  have AW := abc_mul_mono w hr hV (abc_within_self w r) cV mul rV
  exact abc_fold_exchange_back w hc nc hr hr nr hV rV mul AW kl Vl rl Gc
    (check V F G Y cT Vl rl Gc)

/-- The low range has a common height threshold N^(k+1).
    In the high range use the simultaneous residue test. -/
theorem abc_direct_tail (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (test : AbcDirectTest Q e o H) : AbcTail Q e o := by
  intro k hk nk
  obtain ⟨N,hN,nN,check⟩ := test k hk nk
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨I,Nk,_⟩ := abc_power w hN nN hk
  obtain ⟨L,Nj,hL,nL,_⟩ := abc_power w hN nN (rc_succ hk kj)
  refine ⟨L,hL,nL,?_⟩
  intro a b c n r l x y base kl ck rl yx
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w base
  refine (abc_order w hc hL).resolve_right ?_
  intro high
  obtain ⟨T,probe,_⟩ := abc_direct_probe w base hH
  obtain ⟨V,hV,cT⟩ := cd_mul w hc probe.1
  obtain ⟨B,hB,Nr⟩ := cd_mul w hN hr
  have cV := divisor_within w hc (aq_live w cT nc probe.2.1) ⟨T,probe.1,cT⟩
  have bound : AbcEstimate Q e o c r k e := by
    rcases abc_order w hV hB with small|big
    · exact abc_fold_limit w hc hr nr hN nN hk Nk kj Nj Nr (within_trans w cV small) high
    exact abc_direct_back w base probe.1 probe.2.1 kl (rc_succ hk kl)
      (check a b c n r T V B l base probe cT Nr big kl)
  exact read_no_back w yx (bound x y y ⟨ck,⟨l,kl,rl⟩,am_one_left⟩)

theorem abc_direct_iff (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) : AbcUniform Q e o ↔ AbcDirectTest Q e o H :=
  ⟨abc_direct_forward w hH,fun test => abc_tail_uniform w (abc_direct_tail w hH test)⟩

#print axioms abc_direct_back
#print axioms abc_direct_tail
#print axioms abc_direct_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
