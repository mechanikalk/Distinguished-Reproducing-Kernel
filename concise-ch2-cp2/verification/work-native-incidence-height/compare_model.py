"""Optional coordinate comparison using the earlier completed scalar model.
Run apart from the axiom-free native entry point. This reports all three
dependencies of the model bridge and cannot certify the native theorem list.
"""
from check_entrypoint import W, R, LEAN, read, require, environment
from checkpoint import record
import subprocess
import tempfile

SOURCE = """import NativeIncidenceHeightDimension

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Times)
variable {X : Type} {K : X → X → X → Prop}

open NativeIncidenceDiagram (Relabel plane_iff)
open NativeRelationSelection (orthogonal)

theorem WholeComparison.unit_and_dimension (h : WholeComparison K) :
    (∀ m, Relabel (@orthogonal m) (Links K) → m=2) ∧
    ∃ e f o, ReturnsAt K e f o ∧ (∀ a, AtUnit K a ↔ a=e) ∧
      (∀ a b k, ReturnsAt K a b k → k=o ∧ a=e) ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times (Links K) e f c z w ∧ K x y w) ↔ c=e) := by
  obtain ⟨p,r⟩ := h.exact_geometry
  exact ⟨fun m l => (plane_iff m).mp (l.plane.mpr p),r⟩

#print axioms WholeComparison.unit_and_dimension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
"""

if __name__ == "__main__":
    receipt = read(record(W / "NativeIncidenceHeightDimension.lean")["build_result"])
    with tempfile.TemporaryDirectory(dir=W) as tmp:
        src = W / tmp / "CoordinateComparison.lean"
        src.write_text(SOURCE)
        run = subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)], cwd=R,
                             env=environment(receipt["LEAN_PATH"]), text=True, capture_output=True)
        print(run.stdout, run.stderr, end="")
        run.check_returncode()
        require(" ".join(run.stdout.split()).endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"),
                "Review the coordinate comparison dependencies")
