import ParticleCompositionTrace
import ParticleCompositionSelect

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

/-- Compare the additive reading and the independent pair response
    on every resolved cubic at the unit. A nonzero graph need not be the
    particular representative constructed from the primitive factors. -/
theorem particle_composition_cubes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g) (rn : Aligned Q e n)
    (ck : TableAction K R') (dk : TableAction K S')
    (hd : PowerSpace Q e o K t D' ∧ AxisWeight Q e o K L o D' ∧ D' x e)
    (hu : PowerSpace Q e o K t U' ∧ AxisWeight Q e o K L e U' ∧ U' x e)
    (hv : PowerSpace Q e o K t V' ∧ AxisWeight Q e o K L r V' ∧ V' x e)
    (hw : PowerSpace Q e o K t W' ∧ AxisWeight Q e o K L t W' ∧ W' x e)
    (td : TraceGain Q e o R' S' D' h) (tu : TraceGain Q e o R' S' U' e)
    (tv : TraceGain Q e o R' S' V' e) (tw : TraceGain Q e o R' S' W' h)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
      AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
      ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
       (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
       (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
       (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h)) := by
  intro i F' pos pf wf live
  have idx := ((particle_line_reports w kc lp two three four pos.1 i).mp pos.2).1
  have read : ∀ z, Φ t i z ↔ IntrinsicSum Q e z i :=
    fun z => (values t i pos z).trans (particle_composition_cubic w neg tn rn)
  have fromHit : ∀ {j p} {G' : X → X → Prop}, SameRow Q i j →
      (PowerSpace Q e o K t G' ∧ AxisWeight Q e o K L j G' ∧ G' x e) →
      TraceGain Q e o R' S' G' p → ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u p := by
    rintro j p G' ij ⟨pg,wg,gx⟩ gain
    have same : AxisWeight Q e o K L i G' := by
      intro T' kt lt fix s phase
      obtain ⟨a,sa,move⟩ := wg T' kt lt fix s phase
      exact ⟨a,rpow_move w sa am_refl (am_rev ij) am_refl,move⟩
    have tf := particle_composition_trace w kc lp two three four pos.1 idx pg same
      ⟨x,e,gx,am_one_live w⟩ pf wf gain
    intro u
    have jp : JointMode Q e o K R' S' t p F' := ⟨pf,tf⟩
    exact ⟨fun got => (particle_joint_indices w kc two three ck dk
      (show JointMode Q e o K R' S' t u F' from ⟨pf,got⟩) jp live).2,
      fun up => particle_trace_row w tf up⟩
  have atRow : ∀ {z j}, SameRow Q i j → IntrinsicSum Q e z j → Φ t i z :=
    fun eq add => (read _).mpr ((ag_rows w am_refl am_refl eq).mpr add)
  refine ⟨read,?_⟩
  rcases (particle_spectrum w kc two three).mp idx with io|ie|ir|it
  · exact .inl ⟨io,atRow io neg,fromHit io hd td⟩
  · exact .inr (.inl ⟨ie,atRow ie ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,
      fromHit ie hu tu⟩)
  · exact .inr (.inr (.inl ⟨ir,atRow ir two,fromHit ir hv tv⟩))
  exact .inr (.inr (.inr ⟨it,atRow it (an_swap w three),fromHit it hw tw⟩))

#print axioms particle_composition_cubes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
