prelude
import Init.NotationExtra

set_option autoImplicit false
set_option genInjectivity false
universe u v
namespace HistoricalEqualityBoundary

/-- This is the full universe-polymorphic proposition printed for
    Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1. -/
def CrossAux : Prop :=
  ∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (f = g) = (∀ x, f x = g x)

/-- Pointwise equality alone would give equality of dependent functions. -/
theorem requires_extensionality (h : CrossAux.{u,v})
    {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}
    (q : ∀ x, f x = g x) : f = g :=
  Eq.mpr (@h α β f g) q

/-- Even the weakened version with a biconditional has exactly the strength
    of dependent function extensionality on the indicated universes. -/
theorem iff_strength :
    (∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (f = g) ↔ (∀ x, f x = g x)) ↔
    (∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (∀ x, f x = g x) → f = g) := by
  constructor
  · intro h α β f g
    exact (@h α β f g).mpr
  intro h α β f g
  exact ⟨fun eq x => congrFun eq x,@h α β f g⟩

#print axioms CrossAux
#print axioms requires_extensionality
#print axioms iff_strength
end HistoricalEqualityBoundary
