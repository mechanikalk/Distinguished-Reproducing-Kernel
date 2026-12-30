import RHPointLawReturn


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}
/-- Coverage at the reference follows from *any* one return. -/
theorem pointlaw_cover (h : PathReturn Q e p q) (x : X) : ContactPath Q e e x x := by
  obtain ⟨_,_,xu,_⟩ := h.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl xu

/-- Every paired change is represented at any covered reference. -/
theorem pointlaw_paths (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x) (pair : Contact.Paired Q H G) :
    ∃ p q, PathReturn Q e p q ∧ (∀ x i, H x i → ContactPath Q e p x i) ∧
      ∀ y j, G y j → ContactPath Q e q y j := by
  obtain ⟨p,ep⟩ := pair.1.1 e
  obtain ⟨q,eq⟩ := pair.2.1.1 e
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp pair))
  exact ⟨p,q,incidence_return.mpr (incidence_pair sym cover pair ep eq),
    fun x _ xi => incidence_lift pair ep xi (cover x),
    fun y _ yj => incidence_lift swap eq yj (cover y)⟩

theorem pointlaw_match (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x) :
    ReturnMatch Q e x y u v ↔ Contact.Match Q x y u v := by
  constructor
  · intro h H G pair i j xi uj
    obtain ⟨p,q,r,f,_⟩ := pointlaw_paths sym cover pair
    exact h p q r i j (f x i xi) (f u j uj)
  exact fun h _ _ r => h _ _ (incidence_return.mp r)

#print axioms pointlaw_cover
#print axioms pointlaw_paths
#print axioms pointlaw_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
