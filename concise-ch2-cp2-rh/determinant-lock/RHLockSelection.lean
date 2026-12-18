import RHLockLaws

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

open Concise.NativeIncidencePlane (Origin)

theorem lock_from_solution {K L : X → X → X → Prop} (sol : rax_solution Q e K L) :
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧
      lock_laws w ∧ hs_member K L (lock_laws w) := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := lock_all w
  exact ⟨o,f,M,D,P,w,ra_origin w,laws,(hs_member_rule sol _).mp laws⟩

/-- The very same two graphs record the input, the determinant laws and
    the recording rule at every self-contacting reference. -/
theorem selected_lock (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧ lock_laws w ∧
      hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ lock_laws w ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨hit,each⟩ := directional_select given
  refine ⟨hit,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,_⟩ := each e ee
  obtain ⟨o,f,M,D,P,w,blank,laws,_⟩ := lock_from_solution sol
  exact ⟨sol,o,f,M,D,P,w,blank,laws,
    (hs_member_rule sol _).mp ⟨directional_recover sol ee,laws,hs_member_rule sol⟩⟩

/-- A nonempty example without an external scalar type or an input table. -/
theorem closed_lock :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Q e e ∧ Origin Q o ∧
      rax_solution Q e K L ∧ lock_laws w ∧
      hs_member K L (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ lock_laws w ∧ ∀ Z, Z ↔ hs_member K L Z) := by
  obtain ⟨X,Q,given⟩ := directional_exists
  obtain ⟨⟨e,ee⟩,each⟩ := selected_lock given
  obtain ⟨sol,o,f,M,D,P,w,blank,laws,saved⟩ := each e ee
  exact ⟨X,Q,e,_,_,o,f,M,D,P,w,ee,blank,sol,laws,saved⟩

#print axioms lock_from_solution
#print axioms selected_lock
#print axioms closed_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
