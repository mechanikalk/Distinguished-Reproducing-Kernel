import ParticleOrbitTransport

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

/-- Pull a section back to the marked label. Any other section
    displaying its two measured indices gives a representative. -/
theorem particle_orbit_index (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') (sf : PowerSpace Q e o K j F') :
    ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧
      ∀ d h G', SameRow Q j d → SameRow Q n h →
        PowerSpace Q e o K d G' → AxisWeight Q e o K L h G' →
        (∃ x z, G' x z ∧ ¬ SameRow Q z o) → SharedRay Q e o K L G' F' := by
  obtain ⟨u,unit,line⟩ := hit.2.2.2
  have order : SectionOrder Q e o K j := ⟨F',sf.1,hit.2.1,sf.2⟩
  obtain ⟨S',ps,sl,fixed,move⟩ := particle_orbit_reference w kc lp two three sf hit.2.1 unit line
  obtain ⟨n,cn,rep,ws⟩ := (particle_line_equiv w kc lp two three four order ps sl).1.mp fixed
  have idx := ((particle_line_reports w kc lp two three four order n).mp ⟨cn,rep⟩).1
  refine ⟨n,cn,rep,?_⟩
  intro d h G' jd nh pg wg gl
  have pg' : PowerSpace Q e o K j G' := ⟨pg.1,particle_power_rows w pg.2 (am_rev jd)⟩
  have wg' : AxisWeight Q e o K L n G' := by
    intro R' kr lr fix s phase
    obtain ⟨p,pow,gain⟩ := wg R' kr lr fix s phase
    exact ⟨p,rpow_move w pow am_refl (am_rev nh) am_refl,gain⟩
  obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order pg' ps gl idx wg' ws
  have compare := particle_orbit_ratio w kc lp two three pg.1 ps.1 sl ratio
  exact particle_orbit_trans w kc two three pg.1 ps.1 sf.1 compare move

#print axioms particle_orbit_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
