import ParticleTogetherFour
import ParticleTogetherPull
import ParticleTogetherSingle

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

/-- Whenever both axes are mixed, unit return before and after
    the motion tests precisely the whole diagonal. -/
theorem particle_together_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (mix : ∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o)
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ) :
    CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o := by
  constructor
  · rintro ⟨one,next⟩
    obtain ⟨ee,ff⟩ := (once Φ c).mp one
    obtain ⟨gg,hh⟩ := (once Ψ d).mp next
    obtain ⟨u,eu⟩ := kt.total e
    obtain ⟨v,fv⟩ := kt.total f
    obtain ⟨fu,gu,fv',gv⟩ := mix _ _ eu fv
    have basis := particle_primitive_basis w
    have lin := hs_action_linear w kc lp kt
    have marked : PlaneFrame Q e o e u v := ⟨basis.1,lin.1 eu eu basis.2.1,
      lin.1 fv fv basis.2.2.1,lin.1 eu fv basis.2.2.2⟩
    exact particle_together_four w kc lp two three select first second c ee ff marked fu gu fv' gv
      ((move e e u u eu eu o).mp gg) ((move f f v v fv fv o).mp hh)
  intro blank
  have after := (particle_together_move (o:=o) (Q:=Q) kt move).1.mpr blank
  exact ⟨(once Φ c).mpr ⟨blank e,blank f⟩,(once Ψ d).mpr ⟨after e,after f⟩⟩

/-- The test in one mixed frame is as strong as testing every
    simultaneous change together with the original frame. -/
theorem particle_together_all (w : rw_marked Q e o f M D₀ P)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ)
    (compare : CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ q ↔
      SameRow Q q e ∧ ∀ x, Φ x x o) :
    (CoupledTrace Q e o R' S' Φ q ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o := by
  constructor
  · rintro ⟨one,all⟩
    exact compare.mp ⟨one,all _ _ kt d move⟩
  rintro ⟨eq,blank⟩
  refine ⟨particle_together_row w ((once Φ c).mpr ⟨blank e,blank f⟩) (am_rev eq),?_⟩
  intro U' Θ ku ok step
  have after := (particle_together_move (Q:=Q) (o:=o) ku step).1.mpr blank
  exact particle_together_row w ((once Θ ok).mpr ⟨after e,after f⟩) (am_rev eq)

#print axioms particle_together_compare
#print axioms particle_together_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
