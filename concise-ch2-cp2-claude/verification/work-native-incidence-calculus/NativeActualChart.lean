import NativeIncidenceGrid

/-! The zero relation of a solution carries a chart aligned with each
signed input. Its marked points are the actual direction and companion. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
open NativeCompletedPointGeometry (pointAdd)
open NativeCompletedCompanionScalars (scalarAction)
open NativeJointSigned (Family Input direction partner)
variable {I : Type} {sign : Bool}
variable (f : Family I) (hf : Equations f) (s : Input sign I)

def actualChart : ChartMap (zeroSet f) where
  atPoint := frame s
  onto x := ⟨unframe s x 0,unframe s x 1,frame_unframe s x⟩
  inj := by
    intro x y h
    exact (unframe_frame s x).symm.trans ((congrArg (unframe s) h).trans (unframe_frame s y))
  incidence x y := by
    rw [((stable_iff _ _ _).mp (reproduced f hf s).1).2]
    exact frame_orthogonal s x y

theorem actual_point (a b : Scalar) :
    (actualChart f hf s).xy a b=
      vector (pointAdd (scalarAction a (direction s)) (scalarAction b (partner s))) :=
  frame_vec s a b

theorem actual_E : (actualChart f hf s).E=vector (direction s) := frame_first s

theorem actual_F : (actualChart f hf s).F=vector (partner s) := frame_second s

theorem actual_origin : (actualChart f hf s).axisPoint 0=vec 0 0 := by
  symm
  apply ((actualChart f hf s).origin _).mp
  rw [((stable_iff _ _ _).mp (reproduced f hf s).1).2]
  exact (origin_iff _).mpr rfl

end Concise.NativeIncidencePlane
