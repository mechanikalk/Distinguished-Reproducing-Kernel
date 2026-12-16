import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- Compare the labels of two consecutive entries. A single closed
    path at the same middle point must give the same reading under
    every central motion. All motions act on the original table. -/
def hs_path_return {X : Type} (K : X → X → X → Prop) : Prop :=
  let motion (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
      ∀ {x y u v}, M x u → M y v → ∀ z, K x y z ↔ K u v z
  let central (M : X → X → Prop) :=
    motion M ∧ ∀ N, motion N → ∀ {x u v a b},
      M x u → N x v → N u a → M v b → ∀ p q, K a p q ↔ K b p q
  ∀ a b c x y, K a b x → K b c y →
    ∃ d u v, K d b u ∧ K b d v ∧
      ∀ M, central M → ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z

#print axioms hs_path_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
