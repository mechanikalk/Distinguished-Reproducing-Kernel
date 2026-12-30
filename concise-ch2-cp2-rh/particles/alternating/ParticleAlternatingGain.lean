import ParticleAlternatingLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The same motion is applied to both inputs of the response. -/
def JointGain (Q : X → X → Prop) (e o : X) (R' : X → X → Prop)
    (Φ : X → X → X → Prop) (h : X) : Prop :=
  ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → am_mul Q e o h a b

/-- Test the joint gain against the perpendicular phase on points. -/
def JointWeight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i : X) (Φ : X → X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∀ s, AxisPhase Q e o R' s →
    ∃ h, rpow_at Q e o s i h ∧ JointGain Q e o R' Φ h

/-- A simultaneous motion contributes the measured determinant exactly
    once. A nonzero area test recovers the remaining gain. -/
theorem particle_alternating_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ck : TableAction K R') (det : PlaneDet Q e o f R' d)
    (rh : Aligned Q e h) (dh : am_mul Q e o d h k) :
    MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k := by
  obtain ⟨c,_,⟨b,_,cb⟩,single,area⟩ := particle_alternating_area w kc lp ck
  have cd := am_rev (single d det)
  have nc : ¬ SameRow Q c o := fun co => am_one_live w (am_congr w cb am_zero_left co am_refl)
  have rk := am_closed w dh rh
  constructor
  · intro gain x y u v i j xu yv xi uj
    obtain ⟨a,xy⟩ := wa_total w x y
    obtain ⟨p,ca,_⟩ := am_total w (ad_axis w cb) a
    have uv := area x y u v a p xu yv xy ca
    obtain ⟨m,ym⟩ := (particle_span w kc two three pz.1 y).1
    obtain ⟨n,vn⟩ := (particle_span w kc two three pz.1 v).1
    have old := (law x y a m i xy ym).mp xi
    have new := (law u v p n j uv vn).mp uj
    obtain ⟨t,ki,_⟩ := am_total w rk i
    have pt := aq_quad w dh old (am_move w ca cd am_refl am_refl) (gain y v m n yv ym vn) ki
    exact am_move w ki am_refl am_refl (am_congr w pt new am_refl am_refl)
  intro gain y v m n yv ym vn
  rcases ro_cases w y with yo|ny
  · have yy := ap_compat w (ap_zero w y) (am_rev yo) am_refl am_refl
    have vo := (ah_anisotropic w ((hs_action_linear w kc lp ck).1 yv yv yy)).mp am_refl
    exact am_move w (am_zero_right w rh) am_refl
      (am_rev (particle_alternating_zero w kc two three pz ym yo))
      (am_rev (particle_alternating_zero w kc two three pz vn vo))
  obtain ⟨x,a,xy,na⟩ := particle_alternating_live w ny
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨p,ca,_⟩ := am_total w (ad_axis w cb) a
  have uv := area x y u v a p xu yv xy ca
  obtain ⟨i,ai,_⟩ := am_total w (wa_aligned w xy) m
  obtain ⟨j,pj,_⟩ := am_total w (wa_aligned w uv) n
  have ij := gain x y u v i j xu yv ((law x y a m i xy ym).mpr ai) ((law u v p n j uv vn).mpr pj)
  obtain ⟨s,hm,_⟩ := am_total w rh m
  have ps := aq_quad w dh ai (am_move w ca cd am_refl am_refl) hm ij
  exact am_move w hm am_refl am_refl ((am_cancel w (aq_live w ca nc na) ps pj).mpr am_refl)

/-- Exact correspondence of weights, with no division by a phase. -/
theorem particle_alternating_weight (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ci : rc_count Q e o i) (step : IntrinsicSum Q i e j) :
    AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ := by
  constructor
  · intro weight R' ck cl fix s phase
    obtain ⟨h,pow,gain⟩ := weight R' ck cl fix s phase
    obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
    obtain ⟨k,sh,_⟩ := am_total w (ad_axis w unit) h
    have det := particle_alternating_phase w kc lp ck fix phase
    exact ⟨k,rpow_succ pow step sh,
      (particle_alternating_gain w kc lp two three pz law ck det (rpow_axis w pow) sh).mp gain⟩
  intro weight R' ck cl fix s phase
  obtain ⟨k,pow,gain⟩ := weight R' ck cl fix s phase
  obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
  have rs := ad_axis w unit
  obtain ⟨h,rh,ph,_⟩ := rpow_total w rs ci
  obtain ⟨t,sh,_⟩ := am_total w rs h
  have sk := am_move w sh am_refl am_refl (rpow_unique w (rpow_succ ph step sh) pow)
  have det := particle_alternating_phase w kc lp ck fix phase
  exact ⟨h,ph,(particle_alternating_gain w kc lp two three pz law ck det rh sk).mpr gain⟩

#print axioms JointGain
#print axioms JointWeight
#print axioms particle_alternating_gain
#print axioms particle_alternating_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
