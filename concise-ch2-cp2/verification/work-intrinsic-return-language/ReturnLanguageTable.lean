set_option autoImplicit false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- The extra condition on a returning table. The first line recovers the unit from
    a constant row. A cell and its reverse must reproduce the old label's comparison
    with the unit. Diagonal input must admit a diagonal witness. -/
def ptl_cells {X : Type} (K : X → X → X → Prop) : Prop :=
  ∃ o e, (∀ x, K o x e) ∧
    ∀ x y d, K x y d → ∃ a b s t u,
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x = y → a = b)

#print axioms ptl_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
