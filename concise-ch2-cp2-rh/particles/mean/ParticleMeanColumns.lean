import ParticleMeanEntry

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- When the mixed term vanishes, the neighboring area map
    scales the two columns separately by the two squared gains. -/
theorem particle_mean_columns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H')
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) (jo : SameRow Q j o)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (ep : AreaOutput Q e o f I' e p) (fq : AreaOutput Q e o f I' f q) :
    am_mul Q e o m u p ∧ am_mul Q e o n v q := by
  have rm := am_closed w aa (ad_axis w aa)
  have rn := am_closed w bb (ad_axis w bb)
  obtain ⟨_,mi,_⟩ := am_total w rm i
  obtain ⟨_,nk,_⟩ := am_total w rn k
  have other := particle_rephase_fit w first second kr ab fr gr aa bb mi nk fit ih
  have uf := wa_compat w (particle_mean_entry w kc two three ph ri rj rk fit eu) am_refl am_refl jo
  have pf := wa_compat w (particle_mean_entry w kc two three pi (am_closed w mi ri)
    rj (am_closed w nk rk) other ep) am_refl am_refl jo
  have ve := particle_closure_polar w kc two three ph eu fv uf
  have qe := particle_closure_polar w kc two three pi ep fq pf
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  obtain ⟨es,ft⟩ := particle_tripod_ends w kc pi other
  obtain ⟨_,di,ue⟩ := particle_closure_diagonal w kc two three ph eu ei
  obtain ⟨_,ds,pe⟩ := particle_closure_diagonal w kc two three pi ep es
  obtain ⟨_,dk,vf⟩ := particle_closure_diagonal w kc two three ph fv fk
  obtain ⟨_,dt,qf⟩ := particle_closure_diagonal w kc two three pi fq ft
  exact ⟨particle_mean_point w ue uf pe pf (raq_cross w di mi ds) (am_zero_right w rm),
    particle_mean_point w ve vf qe qf (am_zero_right w rn) (raq_cross w dk nk dt)⟩

#print axioms particle_mean_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
