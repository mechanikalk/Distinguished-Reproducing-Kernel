import OPSeptLength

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

variable {S A B Y W V U N : X}

/-- For r+1=q, the two prime-power readings give
    (qY)(pV) = (SB)(r(p−1)) + (pV + Sr). The first two
    products contain Y, so the positive gap contains it too. -/
theorem op_sept_gap (w : rw_marked Q e o f M D P)
    (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k A) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (second : DivisorRead Q e o Y l W)
    (hV : rc_count Q e o V) (sb : am_mul Q e o S B N) (div : CountDvd Q e o Y N)
    (wv : am_mul Q e o W V U) (sa : am_mul Q e o S A U) (pV : am_mul Q e o p V x) :
    ∃ r F g, rc_count Q e o r ∧ IntrinsicSum Q r e q ∧ am_mul Q e o S r F ∧
      IntrinsicSum Q x F g ∧ CountDvd Q e o Y g ∧ Within Q e o Y g := by
  obtain ⟨hA,_,hB⟩ := count_read_counts w first.2
  obtain ⟨hY,_,hW⟩ := count_read_counts w second.2
  obtain ⟨s,hs,se⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨r,hr,re⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨u,hu,sB⟩ := cd_mul w hs hB
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 hA
  have ue := op_geometric w hp pow first se pa sB
  obtain ⟨v,hv,rW⟩ := cd_mul w hr hW
  obtain ⟨m,hm,qy⟩ := cd_mul w hq.1 hY
  have ve := op_geometric w hq full second re qy rW
  have hx := count_mul w hp.1 hV pV
  obtain ⟨F,hF,sr⟩ := cd_mul w hS.1 hr
  obtain ⟨g,xf⟩ := (an_group w).reversible.toProbeSum.total x F
  have hg := count_add w hx hF xf
  obtain ⟨a,_,vx⟩ := cd_mul w hv hx
  obtain ⟨b,_,mx⟩ := cd_mul w hm hx
  have ax := ad_right w (an_group w) ve vx am_one_left mx
  obtain ⟨d,_,rp⟩ := cd_mul w hr hp.1
  have du := aq_quad w rW pV rp wv vx
  have fz := aq_quad w rp sa (aq_comm w sr (cd_axis w hr)) pa du
  obtain ⟨t,_,fu⟩ := cd_mul w hF hu
  have tf := ag_distrib w ue fu (am_one_right w (cd_axis w hF)) fz
  have tg := az_rotate w tf (an_swap w xf) ax
  obtain ⟨c,hc,rs⟩ := cd_mul w hr hs
  have nc := aq_quad w sr (aq_comm w sB (cd_axis w hB)) sb rs fu
  have yt := cd_trans w div ⟨c,hc,nc⟩
  have ym : CountDvd Q e o Y m := ⟨q,hq.1,aq_comm w qy (cd_axis w hY)⟩
  have yg := cd_diff w hY hg yt (cd_trans w ym ⟨x,hx,mx⟩) tg
  have nr : ¬ SameRow Q r o := fun ro =>
    hq.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  have ng : ¬ SameRow Q g o := fun go => aq_live w sr hS.2.1 nr
    (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hF)
      ((ag_rows w am_refl am_refl go).mp xf)).2
  exact ⟨r,F,g,hr,re,sr,xf,yg,divisor_within w hY ng yg⟩

#print axioms op_sept_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
