import NativeOrbitReturnCentre
import NativeOrbitReturnInverse

/-! Extract the two projective tests, signed constructions and two-sided division directly from the predicate-free diagonal equation. No marked exponent is selected. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

def RecoveredGeometry (K : X → X → X → Prop) (e f o : X) :=
  let Q := Links K
  DualTests Q e f o ∧ RayGeometry Q e o ∧ RayArithmetic Q e (Returned Q e f o) ∧
  (∀ x, (TableCentre K x ↔ x=o) ∧ (RowStill K x ↔ x=o) ∧ (Origin Q x ↔ x=o)) ∧
  (∀ x, ConstantRow K o x ↔ x=e) ∧ (∃ y, Partner K e y ∧ ¬ SameRow Q e y) ∧
  Agree (SymmetryProduct K e o) (Times Q e f) ∧
  Agree (SymmetryPairing K e) (Projective.pairing Q e) ∧
  (∀ x y, SymmetryInverse K e x y ↔ SymmetryProduct K e o x y e) ∧
  ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ SymmetryInverse K e x y ∧ SymmetryInverse K e y x ∧
      ∀ z, SymmetryInverse K e x z ∨ SymmetryInverse K e z x → z=y

theorem OrbitSource.geometry (s : OrbitSource K e f o) : RecoveredGeometry K e f o := by
  have d := s.diagonal.tests
  obtain ⟨w,_,p⟩ := s.site
  exact ⟨d,ray_geometry d,ray_arithmetic d (.inl (fun _ _ _ => Iff.rfl)),s.fixed,s.label,s.moving,
    axis_product p w.2.2.1,axis_pairing p w.2.2.1,s.inverse_product,fun _ => s.inverse_value⟩

theorem OrbitSource.arithmetic (s : OrbitSource K e f o) :
    let L := Returned (Links K) e f o
    DrawLaws L ∧ DrawTotal L ∧ DrawIdentities L e o ∧ DrawTruth L e o := by
  have d := s.diagonal.tests
  have v : PencilMeasure (Links K) e f o (Returned (Links K) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  exact ⟨draw_laws d v,draw_total d v,draw_identities d v,draw_truth d v⟩

theorem diagonal_geometry (p : ProbeFrame K e f o) (sep : OrbitSeparated K e)
    (thin : Thin (Links K)) (g : PathEquation K e f o (K e e)) : RecoveredGeometry K e f o :=
  (orbit_source_iff.mpr ⟨p,sep,thin,g⟩).geometry

#print axioms RecoveredGeometry
#print axioms OrbitSource.geometry
#print axioms OrbitSource.arithmetic
#print axioms diagonal_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
