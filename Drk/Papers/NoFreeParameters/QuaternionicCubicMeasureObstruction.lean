import Mathlib.Analysis.Quaternion

/-! The existing half-radius quaternionic marker used in the paper
obstruction. Its definition is retained verbatim under its original name. -/

noncomputable section
namespace Drk.FPL.QuaternionicCubicMeasureObstruction
open Quaternion

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.marker
def marker : ℍ := ⟨1 / 2, 0, 0, 0⟩

end Drk.FPL.QuaternionicCubicMeasureObstruction
