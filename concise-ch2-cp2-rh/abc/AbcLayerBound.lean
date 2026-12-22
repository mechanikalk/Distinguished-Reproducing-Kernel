import AbcRayLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f Y B r t u : X}

/-- Remove the full prime power at each step of the radical length.
    Its exponent is unrestricted. Each removed power divides the same
    original count B and hence costs at most one factor of Y. -/
theorem abc_layer_bound (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (top : ∀ p s a, CountPrime Q e o p → rpow_at Q e o p s a →
      CountDvd Q e o a B → Within Q e o a Y)
    (rad : AbcRadical Q e o B r) (len : CountLength Q e o r t)
    (pow : rpow_at Q e o Y t u) : Within Q e o B u := by
  have supported : AbcSmooth Q e o r B := by
    refine ⟨hB,nB,?_⟩
    intro p hp pB
    exact (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp) pB
  refine tally_induct w len (fun a i => ∀ x z, AbcSmooth Q e o a x →
    CountDvd Q e o x B → rpow_at Q e o Y i z → Within Q e o x z)
    ?_ ?_ B u supported (cd_self w hB) pow
  · intro a i ae io x z hit _ yz
    have ze := (rpow_zero_iff w (cd_axis w hY) io).mp yz
    have xe : SameRow Q x e := by
      refine (hs_row_cases w x e).resolve_right ?_
      intro ne
      obtain ⟨p,hp,px⟩ := count_prime_factor w hit.1 hit.2.1 ne
      obtain ⟨q,hq,pq⟩ := hit.2.2 p hp px
      exact hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl ae)).1
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xe (am_rev ze))⟩
  intro p a b i g l hp ge prev ih pa ig x z hit xB yz
  have ha := (tally_input w prev).1
  have il := (ag_rows w am_refl ge am_refl).mp ig
  obtain ⟨v,yi,hv,_⟩ := abc_power w hY nY (tally_output w (length_weight w) prev)
  obtain ⟨m,lx⟩ := tally_exists w (length_weight w) hit.1 hit.2.1
  obtain ⟨d,md⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨s,h,q,_,_,ps,hq,old,_⟩ := abc_smooth_strip w hp ha pa md hit (abc_length_cap w lx)
  have hh := abc_power_count w hp.1 ps
  have hY' := top p s h hp ps (cd_trans w ⟨q,old.1,hq⟩ xB)
  have qB := cd_trans w ⟨h,hh,aq_comm w hq (cd_axis w old.1)⟩ xB
  exact abc_mul_mono w hh hv hY' (ih q v old qB yi) hq ((rpow_step w yi il).mp yz)

#print axioms abc_layer_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
