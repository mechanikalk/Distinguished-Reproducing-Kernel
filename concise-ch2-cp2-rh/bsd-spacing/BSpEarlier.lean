import BSpFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f j p : X}

/-- Some positive power of the specified prime has a negative reading. -/
def BSpRed (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p : X) : Prop :=
  ∃ k d y, rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o

/-- At a negative divisor sum, the last added coefficient is negative or
    the sum at the preceding power is already negative. The unit stops descent. -/
theorem bsp_red_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (red : BSpRed Q e o (BODiv Q e o F) p) : BSpRed Q e o F p := by
  obtain ⟨k,d,y,pow,_,dy,neg⟩ := red
  have out := bo_repeat_data w data
  have start : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) one
  refine rpow_induct pow (fun _ a => ∀ z, BODiv Q e o F a z →
    Smaller Q e o z o → BSpRed Q e o F p) ?_ ?_ y dy neg
  · intro _ a _ ae z az bad
    have ez := out.2.2 e a e z (count_one w) (am_one_live w) (am_rev ae) start az
    exact (read_no_back w bad ⟨z,count_move w (count_one w) ez,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩).elim
  intro i j a b prev ih ij pa z bz bad
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hb := count_mul w hp.1 ha pa
  have nb := aq_live w pa hp.2.1 na
  obtain ⟨u,au⟩ := out.1 a ha na
  obtain ⟨v,bv⟩ := data.1 b hb nb
  have uv := bv_power w data hp prev pa au bv bz
  have down := fun hv => ih u au (bh_then w ⟨v,hv,uv⟩ bad)
  rcases data.2.1 b v hb nb bv with hv|⟨t,ht,tv⟩
  · exact down hv
  rcases hs_row_cases w t o with to'|nt
  · exact down (rc_null ((rc_add_zero w to').mp (an_swap w tv)))
  exact ⟨j,b,v,rpow_succ prev ij pa,roc_live w (rpow_count prev) ij,bv,
    t,ht,nt,an_swap w tv⟩

theorem bsp_earlier (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (path : BORepeat Q e o F j G) (red : BSpRed Q e o G p) : BSpRed Q e o F p := by
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧
    (BSpRed Q e o H p → BSpRed Q e o F p))
    (fun _ _ => ⟨data,one,fun hit => hit⟩) ?_).2.2 red
  rintro _ _ H ⟨src,unit,ih⟩ _
  exact ⟨bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) unit,
    fun hit => ih (bsp_red_pass w src unit hp hit)⟩

#print axioms BSpRed
#print axioms bsp_red_pass
#print axioms bsp_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
