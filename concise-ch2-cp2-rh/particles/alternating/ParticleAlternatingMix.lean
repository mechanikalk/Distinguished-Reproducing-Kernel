import ParticleAlternatingGain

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

/-- At the ordered frame the area and the second reading both pick
    up the quarter turn. Removing the area gain would force the same
    turn on the linear reading at the fixed unit, where it reads one. -/
theorem particle_alternating_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (ze : Z' e e) (zf : Z' f e) (turn : Turn Q e o s)
    (ck : TableAction K R') (cl : TableAction L R') (fix : R' e e)
    (phase : AxisPhase Q e o R' s) : ¬ ∃ h, JointGain Q e o R' Φ h := by
  rintro ⟨h,gain⟩
  obtain ⟨n,neg,ss⟩ := turn
  have rs := ad_axis w ss
  obtain ⟨v,fv⟩ := cl.total f
  have sf := phase f v (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero) fv
  have ev := area_scale_right w (wa_unit w) sf (am_one_right w rs)
  obtain ⟨u,su,vu⟩ := particle_power_gain w pz.2 (rpow_one w rs) f v e sf zf
  have vs := particle_section_rows w kc pz.1 vu (am_congr w su (am_one_right w rs) am_refl am_refl)
  have old := (law e f e e e (wa_unit w) zf).mpr am_one_left
  have new := (law e v s s n ev vs).mpr ss
  have he := gain e f e v e n fix fv old new
  have hn := am_congr w (am_one_right w (ad_axis w he)) he am_refl am_refl
  have joint : JointGain Q e o R' Φ n := fun x y i j a b xi yj xa ib =>
    am_move w (gain x y i j a b xi yj xa ib) hn am_refl am_refl
  have det := particle_alternating_phase w kc lp ck fix phase
  have single := (particle_alternating_gain w kc lp two three pz law ck det rs ss).mpr joint
  have se := am_congr w (am_one_right w rs) (single e e e e fix ze ze) am_refl am_refl
  exact an_distinct w neg (am_congr w am_one_left ss (am_rev se) (am_rev se))

#print axioms particle_alternating_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
