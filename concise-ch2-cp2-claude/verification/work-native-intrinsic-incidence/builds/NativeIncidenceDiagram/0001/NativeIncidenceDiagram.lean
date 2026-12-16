import NativeReadingsMinimal

/-! Formulas in a single incidence relation. No number, vector or
scalar operation is needed to ask them. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
variable {X : Type}

def Edge (Q : X → X → Prop) := ∃ x y, Q x y

def Fork (Q : X → X → Prop) := ∃ x y z, x≠y ∧ Q x z ∧ Q y z

def Box (Q : X → X → Prop) :=
  ∃ x y z w, x≠y ∧ z≠w ∧ Q x z ∧ Q y z ∧ Q x w ∧ Q y w

def Contact (Q : X → X → Prop) (g : X → X) (u : X) :=
  Q (g (g u)) u ∧ ∀ z, NativeIncidencePlane.Radial Q (g u) z → ¬ Q z u

theorem box_fork {Q : X → X → Prop} (h : Box Q) : Fork Q := by
  obtain ⟨x,y,z,_,hne,_,hx,hy,_⟩ := h
  exact ⟨x,y,z,hne,hx,hy⟩

theorem fork_edge {Q : X → X → Prop} (h : Fork Q) : Edge Q := by
  obtain ⟨x,_,z,_,hx,_⟩ := h
  exact ⟨x,z,hx⟩

#print axioms Contact
#print axioms box_fork
end Concise.NativeIncidenceDiagram
