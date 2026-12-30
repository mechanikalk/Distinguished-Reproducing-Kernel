import RHIncidenceOperations

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type}

/-- The first factor is the unit plus the reading. -/
def PathCubic (Q : X → X → Prop) (e a z : X) :=
  ∃ b c, PathSum Q e e a b ∧ PathMul Q e b b c ∧ PathMul Q e b c z

def PathCompact (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, PathValue Q e x y a ∧ PathCubic Q e a z

/-- Use the opposite reading in the same cubic. Invert its value
    away from the pole and keep the blank output at the pole. -/
def PathPartner (Q : X → X → Prop) (e x y z : X) :=
  ∃ o a b c, (∀ t, ¬ Q o t) ∧ PathValue Q e x y a ∧ PathSum Q e a b o ∧
    PathCubic Q e b c ∧ (((∀ t, ¬ Q c t) ∧ (∀ t, ¬ Q z t)) ∨ PathMul Q e c z e)

#print axioms PathCubic
#print axioms PathCompact
#print axioms PathPartner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
