import ParticleTogetherAxis
import ParticleTogetherDivide
import ParticleTogetherTerm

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

/-- The entire comparison in a single frame is equivalent to
    vanishing on its two marked diagonal entries. -/
theorem particle_together_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (test : Coupling Q e o t K Φ) :
    CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o := by
  constructor
  · intro tr
    exact ⟨particle_together_axis w kc lp two three select neg opp ph kr ks first fr fs test tr,
      particle_together_axis w kc lp two three select neg opp (sixth_reverse w ph) kr ks second gr gs test tr⟩
  rintro ⟨ee,ff⟩ x y u v p l c d i j xu yv xp yl xy uv pl di
  obtain ⟨m,n,gm,fn⟩ := particle_together_divide w kc lp two three select first second test ee ff
  have pf : ∀ x, ∃ a, F' x a := by
    intro x
    obtain ⟨a,xa,_⟩ := ap_total w x e
    exact ⟨a,(first x a).mpr xa⟩
  have pg : ∀ x, ∃ a, G' x a := by
    intro x
    obtain ⟨a,xa,_⟩ := ap_total w x f
    exact ⟨a,(second x a).mpr xa⟩
  have expand := particle_coupling_expand w kc lp two three select first second test
  obtain ⟨_,_,fx,gx,_,_,h₁,h₂,h₃⟩ := (expand x y c).mp xy
  obtain ⟨_,_,fu,gu,_,_,k₁,k₂,k₃⟩ := (expand u v d).mp uv
  obtain ⟨_,_,fp,gp,_,_,p₁,p₂,p₃⟩ := (expand p l i).mp pl
  have vl := back y v l yv yl
  have ga := particle_together_term w ph.2.2 fr gr fs gs pg gm xu yv xp yl vl fx fu fp h₁ k₁ p₁
  have gb := particle_together_term w (am_reverse w ph.2.2) gr fr gs fs pf fn xu yv xp yl vl gx gu gp h₂ k₂ p₂
  exact am_move w am_one_left am_refl am_refl
    ((an_group w).single h₃ (raq_medial w k₃ p₃ ga gb di))

#print axioms particle_together_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
