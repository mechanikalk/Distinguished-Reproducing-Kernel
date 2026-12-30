import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f n k d t m a b : X}

/-- The mask n^(k+1) has the same prime divisors as n, including
    when the earlier power is the unit. -/
theorem bpo_rough_avoid (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (pow : rpow_at Q e o n k d)
    (dn : am_mul Q e o d n t) (i : X) :
    BSpAvoid Q e o n i ↔ BSpAvoid Q e o t i := by
  obtain ⟨hd,_⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have nd := aq_comm w dn (cd_axis w prime.1)
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have power := rpow_succ pow kj nd
  constructor
  · intro good p hp pi pt
    have np := (hs_row_cases w n p).resolve_right (fun ne =>
      (multiplicity_support w hp ((multiplicity_power w prime power p).2 ne)).mp pt am_refl)
    exact good p hp pi (cd_move w (cd_self w prime.1) np am_refl)
  exact fun good p hp pi pn => good p hp pi (cd_trans w pn ⟨d,hd,nd⟩)

/-- At unit spacing the two multiplications by the unit preserve the
    actual input row. This comparison uses no multiplicative law for G. -/
theorem bpo_rough (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (prime : CountPrime Q e o n)
    (pow : rpow_at Q e o n k d) (dn : am_mul Q e o d n t)
    (orig : BOTotal Q e o (BSlSlice Q e o e n G) m a)
    (cut : BOTotal Q e o (BSpRough Q e o t G) m b) : SameRow Q a b := by
  refine bo_prefix (F:=BOScan Q e o (BSlSlice Q e o e n G) o)
    (G:=BOScan Q e o (BSpRough Q e o t G) o) w am_refl ?_ orig cut am_refl
  intro i j p q _ _ _ ij first second
  refine bo_prefix w am_refl ?_ first second ij
  intro x y u v hx nx _ xy left right
  obtain ⟨r,_,er,hit⟩ := left.resolve_right (fun no => no.1 ⟨x,hx,am_one_left⟩)
  have rx := am_congr w am_one_left er am_refl am_refl
  have mask := (bpo_rough_avoid w prime pow dn r).trans (bsp_avoid_move w (am_trans rx xy))
  rcases hit with ⟨miss,uo⟩|⟨keep,s,es,su⟩
  · have vo := (right.resolve_right (fun yes => miss (mask.mpr yes.1))).2
    exact am_trans uo (am_rev vo)
  have yv := (right.resolve_left (fun no => no.1 (mask.mp keep))).2
  have xs := am_congr w er es am_refl am_refl
  exact data.2.2 s y u v (count_move w hx xs) (fun so => nx (am_trans xs so))
    (am_trans (am_rev xs) xy) su yv

#print axioms bpo_rough_avoid
#print axioms bpo_rough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
