import ParticleProductPull

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Two quadratic readings vanishing on the same frame are proportional
    as entire sections. No motion remains in the comparison. -/
theorem particle_product_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (frame : PlaneFrame Q e o e u v) (ph : PowerSpace Q e o K r H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) (hu : H' u o) (hv : H' v o)
    (ps : PowerSpace Q e o K r S') (su : S' u o) (sv : S' v o) :
    ∃ a, SectionRatio Q e o H' S' a ∧ ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a := by
  obtain ⟨R',kr,lr,eu,fv⟩ := frame_action w kc lp (particle_primitive_basis w) frame
  obtain ⟨A',pa,wa,ah⟩ := particle_product_pull w kc lp two three four kr lr eu fv ph hu hv
  obtain ⟨B',pb,wb,bs⟩ := particle_product_pull w kc lp two three four kr lr eu fv ps su sv
  obtain ⟨y,z,hy,nz⟩ := live
  obtain ⟨x,xy⟩ := kr.onto y
  have la : ∃ p q, A' p q ∧ ¬ SameRow Q q o := ⟨x,z,(ah xy z).mpr hy,nz⟩
  have ord : SectionOrder Q e o K r := ⟨A',pa.1,la,pa.2⟩
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  obtain ⟨a,ab,unique⟩ := particle_line_ratio w kc lp two three four ord pa pb la one wa wb
  refine ⟨a,?_,?_⟩
  · intro j m n hj sj
    obtain ⟨i,ij⟩ := kr.onto j
    exact ab i m n ((ah ij m).mpr hj) ((bs ij n).mpr sj)
  intro b ratio
  apply unique b
  intro i m n ai bi
  obtain ⟨j,ij⟩ := kr.total i
  exact ratio j m n ((ah ij m).mp ai) ((bs ij n).mp bi)

#print axioms particle_product_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
