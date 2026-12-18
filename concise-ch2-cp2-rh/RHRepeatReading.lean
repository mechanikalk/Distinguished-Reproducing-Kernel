import Directions

set_option autoImplicit false

namespace Contact

variable {X : Type} (Q : X → X → Prop)

/-- Move the names in each direction onto themselves. -/
def Motion (H : X → X → Prop) :=
  (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
    ∀ {x u}, H x u → ∀ k, A Q k x ↔ A Q k u

/-- Change both inputs while retaining the whole contact table. -/
def Paired (H G : X → X → Prop) :=
  Motion Q H ∧ Motion Q G ∧ ∀ {x y u v}, H x u → G y v → (Q x y ↔ Q u v)

/-- Compare two cells by applying the same tests to their first inputs. -/
def Match (x y u v : X) :=
  ∀ H G, Paired Q H G → ∀ i j, H x i → H u j → (Q i y ↔ Q j v)

/-- Every live reference comparison is itself the comparison
    of what a detectable cell reports in opposite orders.
    The two readings and the new cell are all internal to Q. -/
def Reproduce (e : X) :=
  ∀ a, A Q e a → (∀ t, ¬ Q a t) ∨
    ∃ x y u v, A Q e u ∧ A Q e v ∧
      Match Q x y e u ∧ Match Q y x e v ∧ Match Q e a v u ∧
      ∃ H G i, Paired Q H G ∧ H y i ∧ Q i x

#print axioms Motion
#print axioms Paired
#print axioms Match
#print axioms Reproduce
end Contact
