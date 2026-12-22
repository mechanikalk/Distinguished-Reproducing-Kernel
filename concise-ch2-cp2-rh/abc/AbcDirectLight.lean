import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d z s N r U V W R T k l I : X}

/-- If U ≤ Nr, then rz ≤ s(cU) ≤ (Ns)(rc). The same factor rc
    satisfies (rc)^l ≤ r^l z when l ≤ d. Comparing the two readings
    yields the estimate with coefficient N^l. -/
theorem abc_direct_light (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (cz : rpow_at Q e o c d z)
    (hs : rc_count Q e o s) (hN : rc_count Q e o N)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (cU : am_mul Q e o c U V) (sV : am_mul Q e o s V W)
    (rz : am_mul Q e o r z R) (RW : Within Q e o R W)
    (Nr : am_mul Q e o N r T) (small : Within Q e o U T)
    (kl : IntrinsicSum Q k e l) (ld : Within Q e o l d) (Nl : rpow_at Q e o N l I) :
    AbcEstimate Q e o z s k I := by
  have hz := abc_power_count w hc cz
  have nz := abc_power_live w hc nc cz
  have hT := count_mul w hN hr Nr
  obtain ⟨A,hA,Ns⟩ := cd_mul w hN hs
  obtain ⟨B,hB,rc⟩ := cd_mul w hr hc
  obtain ⟨G,_,sc⟩ := cd_mul w hs hc
  obtain ⟨L,hL,cT⟩ := cd_mul w hc hT
  obtain ⟨F,_,sL⟩ := cd_mul w hs hL
  have TG := raq_cross w sc (aq_comm w cT (cd_axis w hT)) sL
  have AB := aq_quad w Nr sc Ns rc TG
  have VL := abc_mul_mono w hc hT (abc_within_self w c) small cU cT
  have RF := within_trans w RW (abc_mul_mono w hs hL (abc_within_self w s) VL sV sL)
  obtain ⟨p,rl,hp,_⟩ := abc_power w hr nr (rpow_count Nl)
  obtain ⟨q,cl,hq,_⟩ := abc_power w hc nc (rpow_count Nl)
  obtain ⟨u,_,pq⟩ := cd_mul w hp hq
  obtain ⟨v,_,pz⟩ := cd_mul w hp hz
  have Bl := (rpow_product w rc rl cl).mpr pq
  have uv := abc_mul_mono w hp hz (abc_within_self w p) (abc_index_power w hc nc ld cl cz) pq pz
  exact abc_fold_slack w hs hN Ns kl Nl
    (abc_fold_exchange_back w hz nz hA hr nr hB AB rz RF kl Bl rl pz uv)

#print axioms abc_direct_light
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
