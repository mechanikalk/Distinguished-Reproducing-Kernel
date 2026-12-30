import RHCornerBoolean
import RHNormalizeFour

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

/-- For a table with exactly these four names there is a common
    contact of every pair of live points and every cell is decidable. -/
theorem corner_finite (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) (dd : Q d d)
    (all : ∀ x, x = o ∨ x = e ∨ x = f ∨ x = d) :
    (∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t) ∧
    (∀ x, Origin Q x ∨ Q x x) ∧
    (∀ x y, Q x y ∨ ¬ Q x y) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) := by
  have hit (x y : X) (xy : Q x y) : Q x d := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact (zero _ xy).elim
    · exact sym _ _ de
    · exact sym _ _ df
    exact dd
  have split (x : X) : Origin Q x ∨ Q x x := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact .inl zero
    · exact .inr ee
    · exact .inr ff
    exact .inr dd
  have rows (x : X) : Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact .inl am_refl
    · exact .inr (.inl am_refl)
    · exact .inr (.inr (.inl am_refl))
    exact .inr (.inr (.inr am_refl))
  have table := corner_boolean sym zero ee ff fe de df dd rows
  have ef := fe f (.inl (fun _ => Iff.rfl))
  have bits (x : X) : (Q x e ∨ ¬ Q x e) ∧ (Q x f ∨ ¬ Q x f) := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact ⟨.inr (zero _),.inr (zero _)⟩
    · exact ⟨.inl ee,.inr ef⟩
    · exact ⟨.inr (fun h => ef (sym _ _ h)),.inl ff⟩
    exact ⟨.inl de,.inl df⟩
  refine ⟨fun x y i j xi yj => ⟨d,hit x i xi,hit y j yj⟩,split,?_,?_⟩
  · intro x y
    rcases all y with rfl|rfl|rfl|rfl
    · exact .inr (fun h => zero _ (sym _ _ h))
    · exact (bits x).1
    · exact (bits x).2
    rcases split x with empty|xx
    · exact .inr (empty _)
    exact .inl (hit x x xx)
  intro i j a b t
  have first := a e (.inl (fun _ => Iff.rfl))
  have second := b f (.inl (fun _ => Iff.rfl))
  exact (table i t).trans ((or_congr (and_congr first Iff.rfl) (and_congr second Iff.rfl)).trans
    (table j t).symm)

theorem corner_dense (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (split : ∀ x, Origin Q x ∨ Q x x) (cell : ∀ x y, Q x y ∨ ¬ Q x y) :
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) := by
  constructor
  · intro k x
    rcases split k with empty|kk
    · exact ⟨x,.inr (fun h => Exists.elim h (fun t g => empty t g.1)),fun _ _ => Iff.rfl⟩
    rcases cell x k with xk|miss
    · exact ⟨k,.inl (fun _ => Iff.rfl),normalize_read sym meet kk ⟨fun _ => kk,fun _ => xk⟩⟩
    exact ⟨o,.inr (fun h => Exists.elim h (fun t g => zero t g.2)),
      normalize_read sym meet kk ⟨fun h => (miss h).elim,fun h => (zero _ h).elim⟩⟩
  constructor
  · intro a b off
    rcases split a with za|aa
    · exact (off (.inr (fun h => Exists.elim h (fun t g => za t g.1)))).elim
    rcases split b with zb|bb
    · exact (off (.inr (fun h => Exists.elim h (fun t g => zb t g.2)))).elim
    exact meet _ _ _ _ aa bb
  intro a b u v ea eb bu av t
  exact (normalize_dense_path meet bu t).symm.trans ((normalize_dense_path meet eb t).symm.trans
    ((normalize_dense_path meet ea t).trans (normalize_dense_path meet av t)))

#print axioms corner_finite
#print axioms corner_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
