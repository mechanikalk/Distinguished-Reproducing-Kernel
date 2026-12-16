import GaugeLift

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open CycleForms (act)
variable {F : Type} [Fld F] {A H : (Pt F → F) → F}

/-- Both tests use the same positive homogeneous sample functional B.
    Its normalized chart projection still reproduces the compact table.
    The first coordinate is the homogeneous phase. Angular has mass
    four, so the comparison uses four times the normalized marginal. -/
theorem gauge_strict_loss :
    ∃ (D : Type) (_ : Fld D) (A : (Pt D → D) → D) (B : (P3 D → D) → D) (t : D → D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Release.Expands K K ∧ History.Continues K pe pf po ∧
      Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      PosComb B ∧ Reproduces B ∧
      (∀ f : Pt D → D, B (fun w => f (Design.normalize w)) = A f) ∧
      Angular (fun g => four * B (fun w => g w.1)) ∧
      (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) ∧
      four * B (fun w => t w.1) = two ∧
      NormBelow Q pe pf (four * B (fun w => t w.1*t w.1),𝟘) (two,𝟘) ∧
      ¬ NormBelow Q pe pf (two,𝟘) (four * B (fun w => t w.1*t w.1),𝟘) := by
  obtain ⟨D,inst,H,U,t,sep,ph,ang,read,weak,strict⟩ := strict_loss
  obtain ⟨whole,law,_,_,⟨A,pos,rep,hom⟩,_⟩ := show Separation D from sep
  obtain ⟨B,pb,rb,chart,marginal,_⟩ := gauge_lift pos rep hom ph U ang
  have scaled : Angular (fun g => four * B (fun w => g w.1)) :=
    fun a b c d => (marginal (fun e => cu (a + e† * c) * cu (b + e * d))).trans (ang a b c d)
  refine ⟨D,inst,A,B,t,sep,Release.expands whole (fun _ _ _ => Iff.rfl),
    History.persistence law,pos,rep,pb,rb,chart,scaled,read,
    (marginal t).trans (mark_mass ph U ang t read),?_⟩
  rw [marginal (fun z => t z*t z)]
  exact ⟨weak,strict⟩

#print axioms gauge_strict_loss
end Concise.FieldModel.AngularRead
