import ConstructedField
import ClaudeSource
import NativeIncidenceHeightEntry

/- Closed witnesses for the same incidence, arithmetic and comparison tests.
   The finite expressions below give no claim of analytic completeness. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel

open ClaudeModel
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar (Partners)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

def constructedTable := Dual (Q : Pt Extension → Pt Extension → Prop) pe true

theorem constructed_whole : WholeComparison constructedTable := model_whole Extension

theorem table_verifies (P : Prop) : VerifiedBit constructedTable P ↔ P :=
  (model_return Extension).1.source.verified P

/-- Recording uses a proof of P. Reading back cannot supply that proof circularly. -/
theorem verify_proof (P : Prop) (p : P) : VerifiedBit constructedTable P :=
  (table_verifies P).mpr p

theorem both_starts :
    Start (Q : Pt Ground → Pt Ground → Prop) pe pf po ∧
    Start (Q : Pt Extension → Pt Extension → Prop) pe pf po :=
  ⟨model_start,model_start⟩

theorem two_fields :
    WholeComparison (Dual (Q : Pt Ground → Pt Ground → Prop) pe true) ∧
    WholeComparison (Dual (Q : Pt Extension → Pt Extension → Prop) pe true) ∧
    (∀ x : Ground, x*x ≠ -𝟙) ∧
    (∃ i : Extension, i*i = -𝟙 ∧ Fld.conj i = -i ∧ Fld.conj i ≠ i) ∧
    (∀ f : Extension → Ground, f 𝟙 = 𝟙 → (∀ z, f (-z) = -f z) →
      (∀ z w, f (z*w) = f z * f w) → False) :=
  ⟨model_whole Ground,model_whole Extension,no_imaginary,imaginary,incompatible⟩

theorem incidence_witness :
    let I := (Q : Pt Extension → Pt Extension → Prop)
    let K := fun x y z => ∃ A, RowReading I pe x y A z ∧ ¬ ∃ V, Narrow I A V
    Equivalent I (Links K) ∧ (∀ a, AtUnit K a ↔ a=pe) ∧ IntrinsicChart K pe pf po ∧
    Agree K (HeightTable K) ∧ WithinHeight K ∧ FillsHeight K ∧ WholeComparison K :=
  geometry_from_incidence both_starts.2

theorem concrete_source :
    ∃ K : Pt Extension → Pt Extension → Pt Extension → Prop,
      OrbitSource K pe pf po ∧ Equivalent Q (Links K) :=
  model_source Extension

theorem source_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X), OrbitSource K e f o :=
  ClaudeModel.source_exists Extension

/-- A single witness supplies all clauses. No field, incidence, source or
    geometric mark is an argument of this theorem. -/
theorem unconditional :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      Start (Links K) e f o ∧ OrbitSource K e f o ∧ IntrinsicChart K e f o ∧
      PointLogic K ∧ WithinHeight K ∧ FillsHeight K ∧ Agree K (HeightTable K) ∧
      Partners K L e f o ∧ Agree L (HeightPartner K) ∧ ReturnsAt K e f o ∧
      WholeComparison K ∧
      VerifiedBit K (∃ F : Type, Nonempty (Fld F)) ∧
      VerifiedBit K (Start (Links K) e f o) ∧ VerifiedBit K (OrbitSource K e f o) ∧
      VerifiedBit K (IntrinsicChart K e f o) ∧ VerifiedBit K (WholeComparison K) ∧
      VerifiedBit K (∀ P : Prop, VerifiedBit K P ↔ P) := by
  have r := (model_return Extension).1
  have s := r.source
  have z := dual_tests_start.mp s.diagonal.tests
  have b := s.bounds_iff.mpr r
  have p := model_pair Extension
  have w := model_whole Extension
  exact ⟨_,_,_,_,_,_,z,s,s.intrinsic_chart,s.point_logic,b.1,b.2,s.height_iff.mpr r,
    p,(joint_partners_iff.mp p).2.2.2,r,w,(s.verified _).mpr field_exists,
    (s.verified _).mpr z,(s.verified _).mpr s,(s.verified _).mpr s.intrinsic_chart,
    (s.verified _).mpr w,(s.verified _).mpr s.verified⟩

#print axioms constructed_whole
#print axioms table_verifies
#print axioms verify_proof
#print axioms both_starts
#print axioms two_fields
#print axioms incidence_witness
#print axioms concrete_source
#print axioms source_exists
#print axioms unconditional
end Concise.FieldModel
