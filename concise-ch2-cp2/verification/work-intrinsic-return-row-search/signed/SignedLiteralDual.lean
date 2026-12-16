import Init

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- A candidate dual table from one ternary relation. There are no
    named points, arithmetic operations or geometry in the input.
    Correctness on admitted tables is a separate theorem. -/
def hs_dual {X : Type} (K : X → X → X → Prop) (x y z : X) : Prop :=
  let constantRow (a b : X) := ∀ t, K a t b
  let edge (a b : X) := ∃ v w, K a b v ∧ constantRow v w
  let row (a b : X) := ∀ t, edge a t ↔ edge b t
  let full (S : X → X → Prop) :=
    (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) :=
    full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧
    (∀ {a b c d}, S a c → S b d → ∀ t, K a b t ↔ K c d t)
  let quarter (R : X → X → Prop) :=
    action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    (∀ a b c d u, R a b → R b c → R c d → R d u → row u a) ∧
    (∃ a b c, R a b ∧ R b c ∧ ¬ row c a)
  let half (a b : X) := ∃ R, quarter R ∧ ∃ u, R a u ∧ R u b
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  ∃ i v t, (∃ j, constantRow j i) ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)

#print axioms hs_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
