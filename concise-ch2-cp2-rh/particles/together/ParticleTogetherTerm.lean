import ParticleTogetherTest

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

/-- The product of the first reading at x and the opposite
    reading at y is fixed. Only the linear quotient at y changes. -/
theorem particle_together_term (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (pg : ∀ y, ∃ h, G' y h)
    (div : SectionProduct Q e o G' (fun y c => ap_value Q e o y t c) H')
    (xu : R' x u) (yv : R' y v) (xp : S' x p) (yl : S' y l)
    (vl : IntrinsicSum Q v l y)
    (fx : F' x i) (fu : F' u j) (fp : F' p k)
    (base : SectionScale Q e o i H' y d)
    (left : SectionScale Q e o j H' v h)
    (right : SectionScale Q e o k H' l n) : IntrinsicSum Q h n d := by
  obtain ⟨r,yr,ir⟩ := base
  obtain ⟨s,vs,js⟩ := left
  obtain ⟨m,lm,km⟩ := right
  obtain ⟨c,yc⟩ := pg y
  obtain ⟨q,vq⟩ := pg v
  obtain ⟨z,lz⟩ := pg l
  obtain ⟨D,ic,_⟩ := am_total w (ad_axis w ir) c
  have jq := aq_quad w ab ic (fr _ _ _ _ xu fx fu) (gr _ _ _ _ yv yc vq) am_one_left
  have kz := aq_quad w (am_reverse w ab) ic (fs _ _ _ _ xp fx fp) (gs _ _ _ _ yl yc lz) am_one_left
  obtain ⟨U,vu,_⟩ := ap_total w v t
  obtain ⟨V,lv,_⟩ := ap_total w l t
  obtain ⟨W,uv⟩ := (an_group w).reversible.toProbeSum.total U V
  exact ag_distrib w uv (am_compose w jq (div _ _ _ _ vq vu vs) js)
    (am_compose w kz (div _ _ _ _ lz lv lm) km)
    (am_compose w ic (div _ _ _ _ yc (ap_add w vu lv vl uv) yr) ir)

#print axioms particle_together_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
