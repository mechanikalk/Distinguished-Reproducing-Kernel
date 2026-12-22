import ParticleRephaseCarry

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

/-- Comparison at a fixed scale goes both ways. The same scalar
    multiplies each section, before and after moving the inputs. -/
theorem particle_rephase_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ku : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (hc : SectionMove U' H' C') (id' : SectionMove U' I' D') (je : SectionMove U' J' E') (s : X) :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    returns s H' I' J' ↔ returns s C' D' E' := by
  intro returns
  have back : ∀ x y u v a, Reverse U' x u → Reverse U' y v → wa Q e f o x y a → wa Q e f o u v a := by
    intro i j m n a im jn ij
    obtain ⟨b,mn⟩ := wa_total w m n
    exact wa_compat w mn am_refl am_refl (wa_unique w (area m n i j b im jn mn) ij)
  have ch : SectionMove (Reverse U') C' H' := fun {_ _} vu a => (hc vu a).symm
  have di : SectionMove (Reverse U') D' I' := fun {_ _} vu a => (id' vu a).symm
  have ej : SectionMove (Reverse U') E' J' := fun {_ _} vu a => (je vu a).symm
  constructor
  · exact particle_rephase_carry w kc lp (hs_action_reverse ku) back
      (section_scale (F:=C') (G:=H') (R:=Reverse U') (a:=s) ch)
      (section_scale (F:=D') (G:=I') (R:=Reverse U') (a:=s) di)
      (section_scale (F:=E') (G:=J') (R:=Reverse U') (a:=s) ej)
  exact particle_rephase_carry w kc lp ku area
    (section_scale (F:=H') (G:=C') (R:=U') (a:=s) hc)
    (section_scale (F:=I') (G:=D') (R:=U') (a:=s) id')
    (section_scale (F:=J') (G:=E') (R:=U') (a:=s) je)

theorem particle_rephase_law (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ku : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (hc : SectionMove U' H' C') (id' : SectionMove U' I' D') (je : SectionMove U' J' E') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u C' D' E' ↔ SameRow Q u s) ∧
        (returns u D' E' C' ↔ SameRow Q u s) ∧
        (returns u E' C' D' ↔ SameRow Q u s)) → ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s) := by
  intro returns
  rintro ⟨s,rs,ns,sz,only⟩
  refine ⟨s,rs,ns,sz,?_⟩
  intro u ru nu
  obtain ⟨a,b,c⟩ := only u ru nu
  exact ⟨(particle_rephase_order w kc lp ku area hc id' je u).trans a,
    (particle_rephase_order w kc lp ku area id' je hc u).trans b,
    (particle_rephase_order w kc lp ku area je hc id' u).trans c⟩

#print axioms particle_rephase_order
#print axioms particle_rephase_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
