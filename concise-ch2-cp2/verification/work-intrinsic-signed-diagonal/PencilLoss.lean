import PencilCancel
import PencilSpread

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

open Probes (Entries)

/-- The same chart can reproduce, give exact angular averages, and
    cancel the scalar product at the old zero. It can still lose spread
    and fail the squared norm comparison at those same endpoints. -/
theorem pencil_loss :
    ∃ (D : Type) (_ : Fld D) (A : (Pt D → D) → D) (t : D → D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Release.Expands K K ∧ History.Continues K pe pf po ∧
      Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      (∀ x y, A (fun w => kk x (up w) * kk (up w) y) = kk x y) ∧
      Angular (slice A) ∧ slice A across = 𝟘 ∧
      slice A (fun z => across z*(across z)†) ≠ 𝟘 ∧
      (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) ∧
      slice A t = two ∧
      NormBelow Q pe pf (slice A (fun z => t z*t z),𝟘) (two,𝟘) ∧
      ¬ NormBelow Q pe pf (two,𝟘) (slice A (fun z => t z*t z),𝟘) := by
  obtain ⟨D,inst,_,_,no,sq,fix,sk,jj,_⟩ := PhaseGrowth.bounded_parameters
  obtain ⟨z,r,s,unit,mass,cancel⟩ := SixPhase.weights sq fix sk jj
  have sep := separated no unit mass cancel
  let A := SixPhase.average z r s
  have pos : Design.Positive A := SixPhase.positive z r s
  have law : Design.AverageLaw compactPoint A := SixPhase.table unit mass cancel
  have ang : Angular (slice A) :=
    uniform_transfer (SixPhase.ph3 unit mass cancel) (slice_six unit mass)
  have fail : slice A (fun z => across z*(across z)†) ≠ 𝟘 := by
    intro ret
    obtain ⟨i,h,_⟩ := (pencil_rule pos law).mp ret
    exact no i h
  obtain ⟨t,read⟩ := mark_reading D
  have mm : slice A t = two := mark_mass (weighted_chart pos) sliceRatio ang t read
  refine ⟨D,inst,A,t,sep,Release.expands sep.1 (fun _ _ _ => Iff.rfl),
    History.persistence sep.2.1,pos,law,homogeneous pos law,ang,
    slice_cancel unit mass,fail,read,mm,?_⟩
  rw [←mm]
  exact ⟨mark_bound (weighted_chart pos) sliceRatio ang t read,
    fun up => fail ((pencil_spread pos law t read).mpr ⟨ang,up⟩)⟩

#print axioms pencil_loss
end Concise.FieldModel.AngularRead
