import GapRadical
import GapTower
import GapRealization

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- The choice of marks in a putative realization is immaterial.
    The unit must agree with that of the exact return. -/
theorem realization_fourth {F : Type} [Fld F] (real : ∀ a : F, a†=a) :
    letI := Cplx.field real
    let I := (Q : Pt (Cplx F) → Pt (Cplx F) → Prop)
    ∀ P e f i, RealizesKernel P e f i (Dual I pe true) →
      ∃ y : F, (y*y)*(y*y)=𝟙+𝟙 := by
  letI := Cplx.field real
  intro I P e f i g
  obtain ⟨r,eq⟩ := model_return (Cplx F)
  obtain ⟨o,v,s⟩ := realization_marks (model_whole (Cplx F)) g
  obtain ⟨_,rfl⟩ := r.source.chart_marks v.source
  exact fixed_fourth real _ eq (cover_fixed s.2.1)

/-- A single contact defeats even coverage restricted to fixed points. -/
theorem missed_contact (P : Pt Extension → Pt Extension → Prop) (eq : Equivalent Q P) :
    ∃ t : Ground, t*t = 𝟙+𝟙 ∧
      let x : Pt Extension := (Cplx.ofReal t,𝟘)
      ∃ k, Adjoint P pe pf x x ∧ Adjoint P pe pf k k ∧ P x k ∧
        ¬ Realized P pe x ∧ ¬ Realized P pe k := by
  obtain ⟨t,sq,k,ax,ak,hit,g⟩ := contact_fourth fixed P eq
  have no : ¬ ∃ y : Ground, (y*y)*(y*y) = 𝟙+𝟙 := fun ⟨y,u⟩ => no_fourth y u
  exact ⟨t,sq,k,ax,ak,hit,fun s => no (g (.inl s)),fun s => no (g (.inr s))⟩

theorem extension_gap (P : Pt Extension → Pt Extension → Prop) (eq : Equivalent Q P) :
    ¬ FixedCoverage P pe pf ∧ ¬ Continuity.Cover P pe ∧
    (∀ f o, ¬ TotalSupport P pe f o) ∧ (∀ f i, ¬ NativeIncidenceDiagram.LocalBook.Three P pe f i) := by
  have lack : ¬ FixedCoverage P pe pf := by
    obtain ⟨_,_,_,ax,ak,hit,no,other⟩ := missed_contact P eq
    exact fun h => (h _ _ ax ak hit).elim no other
  have nc : ¬ Continuity.Cover P pe := fun h => lack (cover_fixed h)
  have ns : ∀ f o, ¬ TotalSupport P pe f o := fun _ _ s => nc s.2.1
  refine ⟨lack,nc,ns,?_⟩
  intro f i h
  have p := (move_tests (model_tests Extension) eq).1.geometry.spine
  exact ns f po (same_origin_support h p.sweep p.origin).1

theorem no_extension_realization :
    ¬ ∃ P e f i, RealizesKernel P e f i constructedTable := by
  rintro ⟨P,e,f,i,w⟩
  obtain ⟨y,h⟩ := realization_fourth fixed P e f i w
  exact no_fourth y h

theorem completion_gap :
    WholeComparison constructedTable ∧ CentreRoots constructedTable ∧
    PhaseDatum constructedTable pe pf po ∧
    ¬ FixedCoverage (Links constructedTable) pe pf ∧
    ¬ Continuity.Cover (Links constructedTable) pe ∧
    (¬ ∃ P e f i, RealizesKernel P e f i constructedTable) ∧
    VerifiedBit constructedTable (¬ ∃ P e f i, RealizesKernel P e f i constructedTable) := by
  have gap := extension_gap _ (model_return Extension).2
  exact ⟨constructed_whole,extension_roots,centre_witness.2.2.1,gap.1,gap.2.1,
    no_extension_realization,verify_proof _ no_extension_realization⟩

#print axioms realization_fourth
#print axioms missed_contact
#print axioms extension_gap
#print axioms no_extension_realization
#print axioms completion_gap
end Concise.FieldModel
