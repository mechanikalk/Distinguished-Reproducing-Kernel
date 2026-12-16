import GrowthTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {F : Type} [Fld F]

/-- An onto symmetry of the compact table preserves incidence via its
    zero entries. The signed transport law therefore recovers the
    negative labels, including the convention at their poles. -/
theorem transport_negative (g : Pt F → Pt F) (onto : ∀ z, ∃ w, g w = z)
    (keep : ∀ a b, compactPoint (g a) (g b) = compactPoint a b) (x y : Pt F) :
    negPoint (g x) (g y) = negPoint x y := by
  let D := fun a b => g a = b
  have bridge : Bridge Q Q D := by
    refine ⟨fun a => ⟨g a,rfl⟩,onto,?_⟩
    intro a b u v ga gb
    have eq : kk (up (g a)) (up (g b)) = kk (up a) (up b) := by
      rw [kk_up,kk_up]
      exact congrArg Prod.fst (keep a b)
    change g a = u at ga
    change g b = v at gb
    rw [←ga,←gb]
    refine (Q_iff_kernel a b).trans (Iff.trans ?_ (Q_iff_kernel (g a) (g b)).symm)
    rw [eq]
  have trans : Transport (Dual Q pe true) D := by
    refine ⟨bridge.left,bridge.right,?_⟩
    intro a b u v ga gb z
    change g a = u at ga
    change g b = v at gb
    rw [←ga,←gb]
    refine (compact_graph F a b z).trans (Iff.trans ?_ (compact_graph F (g a) (g b) z).symm)
    change compactPoint a b = z ↔ compactPoint (g a) (g b) = z
    rw [keep]
  have neg := (signed_transport_iff (model_tests F).1.geometry.spine bridge).mpr trans
  have same := neg.2.2 (show D x (g x) from rfl) (show D y (g y) from rfl) (negPoint x y)
  exact (chart_negative F _ _ _).mp (same.mp ((chart_negative F x y _).mpr rfl))

#print axioms transport_negative
end Concise.FieldModel.PhaseGrowth
