import ThermalPartnerLarger

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A pairing of two points can be reproduced on any one sphere
    strictly outside both. The zero pairing is obtained transversely.
    The nonzero pairing has room there by the Gram identity. -/
theorem thermal_partner_repeat (w : rw_marked Q e o f M D P) (ee : Q e e)
    (uu : ap_value Q e o u u m) (vv : ap_value Q e o v v n)
    (uv : ap_value Q e o u v p) (aa : ap_value Q e o a a h)
    (mh : ro_less Q e o m h) (nh : ro_less Q e o n h) :
    ∃ b, ap_value Q e o b b h ∧ ap_value Q e o a b p := by
  obtain ⟨q,_,star,back,_⟩ := am_star_total w uv.1
  obtain ⟨i,pq,_⟩ := am_total w uv.1 q
  have pp := hs_pair_product w back pq
  rcases ro_cases w i with zero|live
  · have op := am_rev ((ah_anisotropic w pp).mp zero)
    obtain ⟨_,pg,mg⟩ := mh
    obtain ⟨b,⟨_,_,bb,ab⟩,_⟩ := frame_complete w aa (ro_rise w (ro_diag w uu) pg mg).2
    exact ⟨b,bb,ap_compat w ab am_refl am_refl op⟩
  obtain ⟨j,mn,_⟩ := am_total w uu.1 n
  obtain ⟨k,hh,_⟩ := am_total w aa.1 h
  obtain ⟨g,ng,ig⟩ := (rm_cauchy w uu vv uv (ap_swap w uv star) mn pq).1
  have pj := ro_rise w ng ⟨ro_diag w pp,live⟩ (an_swap w ig)
  have pm : ro_positive Q e o m := ⟨ro_diag w uu,fun z => pj.2 ((am_zero w mn).mpr (.inl z))⟩
  have pn : ro_positive Q e o n := ⟨ro_diag w vv,fun z => pj.2 ((am_zero w mn).mpr (.inr z))⟩
  have ik := thermal_le_lt w ⟨g,ng,ig⟩ (thermal_positive_product_lt w pm pn mh nh mn hh)
  exact thermal_pair_interpolate w ee aa pp live uv.1 ik hh

/-- Strict radial cofinality carries every matched partner output
    to the other collection. Its original pairing is preserved even
    when the points move to a common sphere. -/
theorem thermal_partner_transport (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop}
    (cof : ∀ x r, U' x → ap_value Q e o x x r →
      ∃ y s, V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s) :
    ∀ z, (∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z) →
      ∃ u v, MatchedRows Q e o K L V' u ∧ MatchedRows Q e o K L V' v ∧ L u v z := by
  rintro z ⟨u,v,mu,mv,hit⟩
  obtain ⟨_,_,a,_,uu,vv,aa,mh,nh,sphere⟩ := thermal_partner_cover w kc lp cof mu mv
  obtain ⟨p,c,r,uv,opp,shift,inv⟩ := (lp u v z).mp hit
  obtain ⟨b,bb,ab⟩ := thermal_partner_repeat w ee uu vv uv aa mh nh
  exact ⟨a,b,sphere a aa,sphere b bb,(lp a b z).mpr ⟨p,c,r,ab,opp,shift,inv⟩⟩

#print axioms thermal_partner_repeat
#print axioms thermal_partner_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
