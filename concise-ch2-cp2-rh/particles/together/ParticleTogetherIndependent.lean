import ParticleTogetherRotate
import ParticleTogetherFree
import ParticleTogetherDouble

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

/-- Each measurement may use its own gain. Repeating the change of
    frame gives the sign reversal needed to run the argument backwards. -/
theorem particle_together_independent (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (d : Coupling Q e o t K Ψ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q) (right : CoupledTrace Q e o R' S' Ψ s) :
    SameRow Q q e ∧ SameRow Q s e := by
  have area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fr gr ab xu yv hit
  have dual : ∀ x y u v i, S' x u → S' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fs gs (am_reverse w ab) xu yv hit
  obtain ⟨ki,vw⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pi ih ji hj kh uv
  obtain ⟨kj,wu⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pj ji hj ih ki vw
  have su := (particle_rotation_signs w kc two three neg ph pi pj ⟨kh,uv⟩ ⟨ki,vw⟩ ⟨kj,wu⟩).1
  have sv := (particle_rotation_signs w kc two three neg pi pj ph ⟨ki,vw⟩ ⟨kj,wu⟩ ⟨kh,uv⟩).1
  have sw := (particle_rotation_signs w kc two three neg pj ph pi ⟨kj,wu⟩ ⟨kh,uv⟩ ⟨ki,vw⟩).1
  have active := (particle_together_move (o:=o) (Q:=Q) kh move).2.mpr live
  obtain ⟨Θ,_,next,_⟩ := particle_together_pull w kc lp select kh d
  have twice := particle_together_double w kc lp two three select neg kh su c move next left
  exact ⟨particle_together_free w kc lp two three select neg split ks inv area ih ji hj kh ki kj
      vw wu sv sw c live move left right,
    particle_together_free w kc lp two three select neg split ks inv area ih ji hj kh ki kj
      vw wu sv sw d active next right twice⟩

#print axioms particle_together_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
