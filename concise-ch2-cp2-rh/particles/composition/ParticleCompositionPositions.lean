import ParticleThirdReturn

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

/-- An attained scaling order and one of its thermal projection
    reports. The probe need not specify a section or an axis phase. -/
def Position (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (j i : X) : Prop :=
  SectionOrder Q e o K j ∧ rc_count Q e o i ∧ ShellProjection Q e o j i

/-- Every position is realized by a live section with the reported
    transverse weight. Conversely such a reading supplies the report. -/
theorem particle_composition_positions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∀ j i, Position Q e o K j i ↔
      ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
        SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F' := by
  intro j i
  constructor
  · intro pos
    obtain ⟨index,F',pf,live,weight⟩ := (particle_line_reports w kc lp two three four pos.1 i).mp pos.2
    exact ⟨F',pf,live,index,weight⟩
  rintro ⟨F',pf,live,index,weight⟩
  have order : SectionOrder Q e o K j := ⟨F',pf.1,live,pf.2⟩
  exact ⟨order,(particle_line_reports w kc lp two three four order i).mpr ⟨index,F',pf,live,weight⟩⟩

/-- At a live product in the span, both the reported counts and their
    complementary counts add. Their sum realizes the new shell report. -/
theorem particle_composition_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pi : Position Q e o K i m) (pj : Position Q e o K j n)
    (sf : PowerSpace Q e o K i F') (sg : PowerSpace Q e o K j G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H')
    (wf : AxisWeight Q e o K L m F') (wg : AxisWeight Q e o K L n G')
    (ij : IntrinsicSum Q i j u) (mn : IntrinsicSum Q m n v)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    Position Q e o K u v ∧ PowerSpace Q e o K u H' ∧ AxisWeight Q e o K L v H' := by
  obtain ⟨ph,wh⟩ := particle_line_add w kc two three sf sg sh prod wf wg ij mn
  obtain ⟨a,ca,_,ma,_⟩ := particle_line_gap w kc two three four pi.1 pi.2.1 pi.2.2
  obtain ⟨b,cb,_,nb,_⟩ := particle_line_gap w kc two three four pj.1 pj.2.1 pj.2.2
  obtain ⟨d,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cv := count_add w pi.2.1 pj.2.1 mn
  have cd := count_add w ca cb ab
  have vd := raq_medial w ma nb mn ab ij
  exact ⟨⟨⟨H',sh,live,ph.2⟩,cv,(thermal_projection_iff w).mpr
    ⟨roc_nonnegative w cv,d,roc_nonnegative w cd,vd⟩⟩,ph,wh⟩

#print axioms Position
#print axioms particle_composition_positions
#print axioms particle_composition_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
