set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- One closed sentence in the language of a binary relation with equality.
    Read the final conjunction first. Each name abbreviates point comparisons.
    The two marks are bound together and must pass all six tests at once. -/
def ptl_sentence {X : Type} (Q : X → X → Prop) : Prop :=
  let empty (x : X) := ∀ y, ¬ Q x y
  let radial (x y : X) := x = y ∨ ¬ ∃ t, Q x t ∧ Q y t
  let same (k x y : X) := ∀ t, radial k t → (Q x t ↔ Q y t)
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let aligned (x y : X) := ∃ z, radial x z ∧ row z y
  let quiet (k x : X) := ∀ t, radial k t → ¬ Q x t

  -- An arrow x → y agrees with k → a at every common neighbor.
  let link (k a x y : X) :=
    aligned x y ∧ ∀ t, Q k t → Q x t → ∃ w, aligned t w ∧ Q a w ∧ Q y w
  ∃ e o : X,
    let trace (a x y : X) :=
      (empty x → empty y) ∧ link e a x y ∧
      ∀ u, (∃ t, Q e t ∧ Q u t) → ∃ v, link e a u v ∧ link u v x y
    let line (a : X) :=
      (∀ x, ∃ y, trace a x y) ∧ (∀ y, ∃ x, trace a x y) ∧
      ∀ x y, trace a x y → ∀ k, aligned k x ↔ aligned k y
    let pair (a b : X) :=
      line a ∧ line b ∧
      ∀ x y u v, trace a x u → trace b y v → (Q x y ↔ Q u v)

    -- 1. Read edges backwards out of the reference direction.
    let reverse := ∀ a b, radial e a → Q a b → Q b a

    -- 2. Build the shift from a grid of comparisons.
    let corner (f d : X) := same e e d ∧ same f f d
    let grid (f a b z : X) :=
      radial e a ∧ radial e b ∧ same e a z ∧
      ∃ d w, corner f d ∧ radial d w ∧ same e b w ∧ same f z w
    let plus (f a b c : X) :=
      radial e c ∧ ∃ z d, grid f a b z ∧ corner f d ∧ same d z c
    let step (f x y : X) :=
      ∃ a b c d u v, grid f a b e ∧ grid f c d x ∧
        plus f a c u ∧ plus f b d v ∧ grid f u v y
    let shift :=
      ∃ f a, (∀ x, ∃ y, step f x y) ∧ (∀ y, ∃ x, step f x y) ∧
        (∀ k x y u v, ¬ empty k → step f x u → step f y v → (same k x y ↔ same k u v)) ∧
        step f a o ∧ Q a e ∧ step f o e ∧
        (∀ t, quiet e t → (∃ x, Q x t) → ∃ u v, step f u v ∧ Q u t ∧ Q v t) ∧
        ∀ x y, step f x y → Q x e ∨ ∃ t, radial e t ∧ Q y t

    -- 3. Two quiet comparisons recover the axis.
    let twice (x : X) := ∃ y, ¬ empty y ∧ quiet e y ∧ quiet y x
    let axis := twice e ∧ ∀ x, twice x → ∀ a, radial e a → radial a x

    -- 4. Compare two columns under every paired trace.
    let hit (i x k : X) := ∃ t, trace i k t ∧ Q x t
    let column (k a x y : X) := ∀ i j, pair i j → (hit i x k ↔ hit i y a)
    let directions :=
      ∃ f, ∀ x, ∃ y a b,
        let turn (u v : X) := column e a u v ∧ column f b u v
        (∀ z, ∃ v, turn z v) ∧ (∀ v, ∃ z, turn z v) ∧
        (∀ s t u v, turn s u → turn t v → (Q s t ↔ Q u v)) ∧
        turn x y ∧ radial e y ∧
        ∀ h, radial e h → h = o ∨
          ∃ i, pair h i ∧ trace h e h ∧
            ∃ s t u v, Q s t ∧ (∃ w, trace h s w ∧ turn w u) ∧
              (∃ w, turn t w ∧ trace i w v) ∧ Q u v

    -- 5. Choose two meetings together. Test a crossed edge if both final steps start at e.
    let walk (a b d : X) :=
      ∃ z k, pair z k ∧ pair d d ∧ trace z e z ∧ trace k b z ∧ trace d b a
    let meetings :=
      ∀ a h, radial e a → radial e h → a = o ∨ h = o ∨
        ∃ b k d j, walk a b d ∧ walk h k j ∧
          (b = e → k = e → ∃ x y z w, Q x y ∧
            (∃ u, trace d x u ∧ trace j u z) ∧ (∃ u, trace j y u ∧ trace d u w) ∧ Q z w)

    -- 6. Two steps of a single common action end incident to their starting point.
    let doubleStep := ∃ d x y z, pair d d ∧ trace d x y ∧ trace d y z ∧ Q z x
    reverse ∧ shift ∧ axis ∧ directions ∧ meetings ∧ doubleStep

#print axioms ptl_sentence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
