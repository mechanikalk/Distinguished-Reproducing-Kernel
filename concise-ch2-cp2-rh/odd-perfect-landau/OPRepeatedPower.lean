import OPProjectorFifth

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

/-- Removing the full power from any divisor of a prime power leaves
    only the unit. The exponent may be zero for a unit divisor. -/
theorem op_repeated_power (w : rw_marked Q e o f M D P) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k y) (hb : rc_count Q e o b) (by' : CountDvd Q e o b y) :
    ∃ a, rpow_at Q e o r a b := by
  have ny := (tally_input w ((multiplicity_power w hr pow r).1 am_refl)).2
  have nb : ¬ SameRow Q b o := by
    obtain ⟨v,_,bv⟩ := by'
    exact fun h => ny ((am_zero w bv).mpr (.inl h))
  obtain ⟨a,x,m,_,ra,hm,_,xm,free⟩ := op_strip w hr hb nb
  have hx := op_period_power_count w hr.1 ra
  have mb : CountDvd Q e o m b := ⟨x,hx,aq_comm w xm (cd_axis w hm)⟩
  have me := op_pure_unit w hr pow hm (cd_trans w mb by') free
  have bx := am_congr w xm (am_one_right w (cd_axis w hx)) am_refl me
  exact ⟨a,rpow_move w ra am_refl am_refl (am_rev bx)⟩

/-- Raising a smaller count and a prime to the same positive exponent
    keeps a strict inequality. At zero the two results agree. -/
theorem op_repeated_grow (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hr : CountPrime Q e o r) (xr : Smaller Q e o x r)
    (xa : rpow_at Q e o x a y) (ra : rpow_at Q e o r a b) :
    Within Q e o y b ∧ ((¬ SameRow Q a o) → Smaller Q e o y b) := by
  refine rpow_induct xa (fun i u => ∀ v, rpow_at Q e o r i v →
    Within Q e o u v ∧ ((¬ SameRow Q i o) → Smaller Q e o u v)) ?_ ?_ b ra
  · intro i u io ue v rv
    have ve := (rpow_zero_iff w (cd_axis w hr.1) io).mp rv
    exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩,
      fun ni => (ni io).elim⟩
  intro i j u t xi ih ij xt v rv
  obtain ⟨s,_,ri,_⟩ := rpow_total w (cd_axis w hr.1) (rpow_count xi)
  obtain ⟨hs,ns⟩ := tally_input w ((multiplicity_power w hr ri r).1 am_refl)
  obtain ⟨d,_,xs⟩ := cd_mul w hx hs
  have td := op_within_mul w hx (ih s ri).1 xt xs
  have rs := (rpow_step w ri ij).mp rv
  have dv := op_growth_three_scale w hs ns xr
    (aq_comm w xs (cd_axis w hs)) (aq_comm w rs (cd_axis w hs))
  have tv := (op_bound w (count_mul w hr.1 hs rs)
    (count_mul w hx (op_period_power_count w hx xi) xt)).resolve_left
    (fun vt => read_no_back w dv (within_trans w vt td))
  obtain ⟨g,hg,ng,tg⟩ := tv
  exact ⟨⟨g,hg,tg⟩,fun _ => ⟨g,hg,ng,tg⟩⟩

#print axioms op_repeated_power
#print axioms op_repeated_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
