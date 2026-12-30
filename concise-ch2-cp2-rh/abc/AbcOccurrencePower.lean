import AbcOccurrencePrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n p : X}

/-- A positive index divides every occurring multiplicity precisely
    when the count is a power at that index. In the extracted remainder
    each multiplicity is smaller than p, so no positive multiple survives. -/
theorem abc_occurrence_power (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    AbcOccurrenceCommon Q e o n p ↔ ∃ x, rc_count Q e o x ∧ rpow_at Q e o x p n := by
  obtain ⟨m,hm,mp⟩ := (rc_cases hp).resolve_left np
  constructor
  · intro common
    obtain ⟨x,d,u,hx,nx,hd,nd,xp,ud,cap⟩ := abc_extract w hn nn hm mp
    have de : SameRow Q d e := by
      refine (hs_row_cases w d e).resolve_right ?_
      intro ne
      obtain ⟨q,hq,qd⟩ := count_prime_factor w hd nd ne
      have qn := cd_trans w qd (show CountDvd Q e o d n from
        ⟨u,abc_power_count w hx xp,aq_comm w ud (cd_axis w hd)⟩)
      obtain ⟨i,ti⟩ := tally_exists w (hit_weight w q) hx nx
      obtain ⟨j,tj⟩ := tally_exists w (hit_weight w q) hd nd
      have hi := tally_output w (hit_weight w q) ti
      have hj := tally_output w (hit_weight w q) tj
      obtain ⟨a,_,ip⟩ := cd_mul w hi hp
      obtain ⟨k,aj⟩ := (an_group w).reversible.toProbeSum.total a j
      have tk := tally_product w (abc_block_power w ti xp ip) tj ud aj
      have pj := cd_diff w hp hj ⟨i,hi,aq_comm w ip (cd_axis w hp)⟩ (common q k hq qn tk) aj
      have nj := (multiplicity_support w hq tj).mp qd
      exact read_no_back w (show Smaller Q e o m p from ⟨e,count_one w,am_one_live w,mp⟩)
        (within_trans w (divisor_within w hp nj pj) (cap q j hq tj))
    have un := am_congr w (am_one_right w (rpow_axis w xp)) ud am_refl (am_rev de)
    exact ⟨x,hx,rpow_move w xp am_refl am_refl un⟩
  rintro ⟨x,hx,xp⟩ q k hq _ tk
  obtain ⟨u,_,xm,_⟩ := rpow_total w (cd_axis w hx) hm
  have nx : ¬ SameRow Q x o := fun xo =>
    nn ((am_zero w ((rpow_step w xm mp).mp xp)).mpr (.inl xo))
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w q) hx nx
  have hi := tally_output w (hit_weight w q) ti
  obtain ⟨a,_,ip⟩ := cd_mul w hi hp
  have ak := tally_unique w (hit_weight w q) (abc_block_power w ti xp ip) tk
  exact ⟨i,hi,am_move w (aq_comm w ip (cd_axis w hp)) am_refl am_refl ak⟩

#print axioms abc_occurrence_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
