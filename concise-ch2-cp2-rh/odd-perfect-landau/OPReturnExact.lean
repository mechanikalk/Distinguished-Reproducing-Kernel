import OPLowerMiss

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

/-- Each step in the outer power adds the inner exponent. -/
theorem op_iterated_power (w : rw_marked Q e o f M D P)
    (xb : rpow_at Q e o x b z) (zr : rpow_at Q e o z r v)
    (br : am_mul Q e o b r c) : rpow_at Q e o x c v := by
  have ab := cd_axis w (rpow_count xb)
  refine rpow_induct zr (fun i u => ∀ j, am_mul Q e o b i j → rpow_at Q e o x j u)
    ?_ ?_ c br
  · exact fun _ _ io ue _ bi => rpow_null xb.1 ((am_zero w bi).mpr (.inr io)) ue
  intro i k u y _ ih ik zu j bk
  obtain ⟨l,bi,_⟩ := am_total w ab i
  have lb := ag_distrib w ik bi (am_one_right w ab) bk
  exact rpow_add w xb (ih l bi) (an_swap w lb) zu

/-- At exponent b the gap from one is a multiple of tb. Raising
    to r multiplies that gap by a count of the form r + gap·m,
    supplying the next factor r. -/
theorem op_return_lift (w : rw_marked Q e o f M D P) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k b) (ht : rc_count Q e o t) (rt : CountDvd Q e o r t)
    (hu : rc_count Q e o u) (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x)
    (ta : am_mul Q e o t b a) :
    ∃ z g, rpow_at Q e o x b z ∧ IntrinsicSum Q e g z ∧ CountDvd Q e o a g := by
  refine rpow_induct pow (fun _ b => ∀ a, am_mul Q e o t b a →
    ∃ z g, rpow_at Q e o x b z ∧ IntrinsicSum Q e g z ∧ CountDvd Q e o a g)
    ?_ ?_ a ta
  · intro _ b _ be a ta
    have hx := count_add w (count_one w) (count_mul w ht hu tu) ey
    have eq := am_congr w ta (am_one_right w (cd_axis w ht)) am_refl be
    exact ⟨x,y,rpow_move w (rpow_one w (cd_axis w hx)) am_refl (am_rev be) am_refl,
      ey,u,hu,am_move w tu (am_rev eq) am_refl am_refl⟩
  intro _ _ b c old ih _ rb a ta
  have hb := (tally_input w ((multiplicity_power w hr old r).1 am_refl)).1
  obtain ⟨l,hl,tb⟩ := cd_mul w ht hb
  obtain ⟨z,g,xb,eg,i,hi,li⟩ := ih l tb
  have hg := count_mul w hl hi li
  have lg : CountDvd Q e o l g := ⟨i,hi,li⟩
  have rg := cd_trans w (cd_trans w rt ⟨b,hb,tb⟩) lg
  obtain ⟨v,_,zr,_⟩ := rpow_total w (rpow_axis w xb) hr.1
  obtain ⟨m,h,s,j,_,_,_,hm,gm,rh,gs,ej,_⟩ := op_return_triangle w hr hg rg eg zr
  have hs := count_add w hr.1 (count_mul w hg hm gm) rh
  have rs := cd_add w (cd_self w hr.1) (cd_trans w rg ⟨m,hm,gm⟩) rh
  have br := aq_comm w rb (cd_axis w hb)
  exact ⟨v,j,op_iterated_power w xb zr br,ej,
    op_pair_dvd w hr.1 hs lg rs (am_compose w tb br ta) gs⟩

/-- The return at b persists at every multiple of b. -/
theorem op_return_converse (w : rw_marked Q e o f M D P) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (rt : CountDvd Q e o r t) (hu : rc_count Q e o u)
    (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x) (ta : am_mul Q e o t b a)
    (wn : rpow_at Q e o x n v) (bn : CountDvd Q e o b n) :
    CongruentCount Q e o a v e := by
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hr pow r).1 am_refl)
  have ha := count_mul w ht hb ta
  have na := aq_live w ta nt nb
  have hx := count_add w (count_one w) (count_mul w ht hu tu) ey
  obtain ⟨z,g,xb,eg,i,hi,ai⟩ := op_return_lift w hr pow ht rt hu tu ey ta
  exact op_multiple_return w hx ha na xb wn bn
    (residue_symm (residue_add_multiple w (count_one w) ha na hi ai eg))

/-- When r is odd and misses u, the return exponents modulo tb
    are exactly the multiples of b. -/
theorem op_return_exact (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (rt : CountDvd Q e o r t) (hu : rc_count Q e o u) (nu : ¬ CountDvd Q e o r u)
    (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x) (ta : am_mul Q e o t b a)
    (wn : rpow_at Q e o x n v) :
    CongruentCount Q e o a v e ↔ CountDvd Q e o b n :=
  ⟨op_return_order w two hr odd pow ht nt rt hu nu tu ey ta wn,
    op_return_converse w hr pow ht nt rt hu tu ey ta wn⟩

#print axioms op_iterated_power
#print axioms op_return_lift
#print axioms op_return_converse
#print axioms op_return_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
