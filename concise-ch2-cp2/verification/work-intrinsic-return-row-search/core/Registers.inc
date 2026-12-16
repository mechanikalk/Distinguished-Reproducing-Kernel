/- Register replacement and its two pointwise equations.
   No equality between functions is needed. -/
namespace Function
universe u v
variable {α : Sort u} {β : α → Sort v} [DecidableEq α]

def update (f : ∀ a, β a) (a' : α) (v : β a') (a : α) : β a :=
  if h : a = a' then Eq.ndrec v h.symm else f a

theorem update_self (a : α) (v : β a) (f : ∀ x, β x) : update f a v a = v :=
  dif_pos rfl

theorem update_of_ne {a a' : α} (h : a ≠ a') (v : β a') (f : ∀ x, β x) :
    update f a' v a = f a :=
  dif_neg h

end Function

theorem scCore_congr {α β γ : Type} (f : α → β → γ) {x y : α} {a b : β}
    (u : x = y) (v : a = b) : f x a = f y b := by
  cases u
  cases v
  rfl
