import ClaudeTable
import ClaudeDesign

/-! The bridge between the relational table and positive reproduction, on the model plane.
The table's labels are kernel values, its empty label is incidence, and a positive reproducing
functional exists exactly on the side of the nontrivial involution that has been tested: it exists
with a conjugated square root of minus one and cannot exist with the identity involution. -/

set_option autoImplicit false
namespace Concise.ClaudeModel
open Fld
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed (Dual)
variable {F : Type} [Fld F]

/-- Two points are incident exactly when their cell of the table is labelled by the origin. -/
theorem table_zero (x y : Pt F) : Q x y ↔ Dual Q pe true x y po := by
  refine (Q_iff_kernel x y).trans (Iff.trans ?_ dual_iff.symm)
  exact ⟨fun k => by rw [k]; rfl, fun e => (ax_inj e).symm⟩

/-- Under a reproducing functional every label of the table is the average of products of
labels: the label at `(x, y)` is the value of the functional on `z ↦ K(x, z) K(z, y)`. -/
theorem table_average {L : (P3 F → F) → F} (r : Reproduces L) (x y z : Pt F) :
    Dual Q pe true x y z ↔ z = ax (L (fun w => kk (up x) w * kk w (up y))) := by
  refine dual_iff.trans ?_
  rw [r (up x) (up y)]

/-- Positive reproduction is impossible when the involution is the identity. -/
theorem reproduction_selects (e : ∃ L : (P3 F → F) → F, PosComb L ∧ Reproduces L) :
    ¬∀ a : F, a† = a :=
  fun hid => real_no_positive_reproduction hid e

/-- Positive reproduction holds when the field has a conjugated square root of minus one. -/
theorem reproduction_exists {j : F} (hj : j * j = -𝟙) (hc : j† = -j) :
    ∃ L : (P3 F → F) → F, PosComb L ∧ Reproduces L :=
  positive_reproduction hj hc

/-- The whole statement for one plane: the start conditions, the table as kernel, and the
dichotomy for positive reproduction. -/
theorem model_bridge :
    (∀ x y z : Pt F, Dual Q pe true x y z ↔ z = ax (kk (up x) (up y))) ∧
    (∀ x y : Pt F, Q x y ↔ Dual Q pe true x y po) ∧
    ((∀ a : F, a† = a) → ∀ L : (P3 F → F) → F, Linear L → ¬ChartReproduces L) ∧
    (∀ j : F, j * j = -𝟙 → j† = -j → ∃ L : (P3 F → F) → F, PosComb L ∧ Reproduces L) :=
  ⟨fun _ _ _ => dual_iff, table_zero, fun hid _ lin => real_no_reproduction hid lin,
    fun _ hj hc => positive_reproduction hj hc⟩

#print axioms table_zero
#print axioms table_average
#print axioms reproduction_selects
#print axioms reproduction_exists
#print axioms model_bridge
end Concise.ClaudeModel
