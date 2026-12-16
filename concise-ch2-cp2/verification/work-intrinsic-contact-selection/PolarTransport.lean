import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

/-- Preserve the raw cubic labels. The comparison relation then
    supplies every scaled probe and hence the uncubed pairing. -/
theorem polar_transport (d : Pt F → Pt F) (onto : ∀ x, ∃ y, d y=x)
    (keep : ∀ x y, compactPoint (d x) (d y)=compactPoint x y) (x y : Pt F) :
    h (d x) (d y)=h x y := by
  let K := Entries (compactPoint (F:=F))
  let D := fun a b => d a=b
  obtain ⟨r,equiv⟩ := ReflectionExamples.model_frame F
  have tr : Transport K D := by
    refine ⟨fun a => ⟨_,rfl⟩,onto,?_⟩
    intro a b c t ac bt z
    change d a=c at ac
    change d b=t at bt
    subst c
    subst t
    change compactPoint a b=z ↔ compactPoint (d a) (d b)=z
    rw [keep]
  have pair (x y : Pt F) : Projective.pairing (Links K) pe x y (h x y,𝟘) :=
    (equiv.pairing pe _ _ _).mp (pair_grid (model_tests F).1.geometry.spine
      (model_grid x.1 x.2) (model_grid y.1 y.2) (model_adjoint _) (model_adjoint _)
      (model_times _ _) (model_times _ _) (model_plus _ _))
  have probes := (r.source.transport_probes D).mp tr
  exact congrArg Prod.fst ((probe_equal r.spine (pair x y) (pair (d x) (d y))).mp
    (probes.2.2 (show D x (d x) from rfl) (show D y (d y) from rfl))).symm

#print axioms polar_transport
end Concise.FieldModel.PolarLift
