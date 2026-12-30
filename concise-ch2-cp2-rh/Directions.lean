import Init

namespace Contact

variable {X : Type} (Q : X → X → Prop)

/-- Two names have the same row. -/
def Row (x y : X) := ∀ t, Q x t ↔ Q y t

/-- (4) The direction determined by k. -/
def A (k x : X) := Row Q x k ∨ ¬ ∃ t, Q k t ∧ Q x t

/-- (5) Agreement in that direction. -/
def Agree (k x y : X) := ∀ t, A Q k t → (Q x t ↔ Q y t)

/-- All directional readings together recover exactly the original row agreement. -/
theorem whole (x y : X) : Row Q x y ↔ ∀ k, Agree Q k x y := by
  constructor
  · exact fun r _ t _ => r t
  · exact fun readings t => readings t t (.inl (fun _ => Iff.rfl))

end Contact
