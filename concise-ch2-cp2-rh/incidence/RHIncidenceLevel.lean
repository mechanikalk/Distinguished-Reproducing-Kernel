import RHIncidenceOperations

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- Compare with the additive opposite in the second position. -/
def PathOpposite (Q : X → X → Prop) (e x y : X) :=
  ∃ n b, (∀ t, ¬ Q b t) ∧ PathSum Q e y n b ∧ Q x n

/-- At the chosen mark, diagonal contact determines the presentation.
    Both branches are formulas on the original relation. -/
def PathLevel (Q : X → X → Prop) (e x y : X) :=
  (Q e e ∧ Q x y) ∨ (¬ Q e e ∧ PathOpposite Q e x y)

#print axioms PathOpposite
#print axioms PathLevel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
