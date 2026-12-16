import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- A single table and point quantifiers. One diagonal reading and
    its reflection serve the entire column. Only the closing edge,
    its labels and the common outputs depend on the old entry. -/
def hs_point_return {X : Type} (K : X → X → X → Prop) : Prop :=
  let edge (a b : X) := ∃ z w, K a b z ∧ ∀ t, K z t w
  let link (a b : X) := edge a b ∨ edge b a
  let blank (a : X) := ∀ b, ¬ link a b
  let ray (a b : X) := a=b ∨ ¬ ∃ t, link a t ∧ link b t
  let agree (i a b : X) := ∀ w, ray i w → (link a w ↔ link b w)
  let mirror (o x y : X) :=
    ∃ i j d z, ¬ blank i ∧ ¬ blank j ∧ ¬ blank d ∧
      (∀ w, agree i o w → agree d o w → blank w) ∧
      agree i o x ∧ agree i o y ∧ agree j o z ∧ agree d x z ∧
      ∀ t, agree i z t → agree j y t → agree d o t
  ∃ o e y j, blank o ∧ K o o e ∧ K e e y ∧ mirror o y j ∧
    ∀ a x, K a e x → ∃ d u v k s t, K d e u ∧ K e d v ∧ mirror o v k ∧
      K x y s ∧ K u v s ∧ K x j t ∧ K u k t

#print axioms hs_point_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
