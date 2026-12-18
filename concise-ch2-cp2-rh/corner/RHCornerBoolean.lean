import RHCornerCollapse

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

/-- The collapsed table has precisely the intersection rule on
    two bits. Repeated names do not affect the formula. -/
theorem corner_boolean (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) (dd : Q d d)
    (rows : ∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d)
    (x y : X) :
    Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f) := by
  have ef := fe f (.inl (fun _ => Iff.rfl))
  rcases rows x with h|h|h|h
  · exact ⟨fun xy => (zero y ((h y).mp xy)).elim,fun b => b.elim
      (fun a => (zero e ((h e).mp a.1)).elim) (fun a => (zero f ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inl ⟨(h e).mpr ee,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (h y).mpr (sym _ _ a.2)) (fun a => (ef ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inr ⟨(h f).mpr ff,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (ef (sym _ _ ((h e).mp a.1))).elim) (fun a => (h y).mpr (sym _ _ a.2))⟩
  have xe := (h e).mpr de
  have xf := (h f).mpr df
  rcases rows y with g|g|g|g
  · exact ⟨fun xy => (zero x ((g x).mp (sym _ _ xy))).elim,fun b => b.elim
      (fun a => (zero e ((g e).mp a.2)).elim) (fun a => (zero f ((g f).mp a.2)).elim)⟩
  · exact ⟨fun _ => .inl ⟨xe,(g e).mpr ee⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xe))⟩
  · exact ⟨fun _ => .inr ⟨xf,(g f).mpr ff⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xf))⟩
  exact ⟨fun _ => .inl ⟨xe,(g e).mpr de⟩,
    fun _ => (h y).mpr (sym _ _ ((g d).mpr dd))⟩

/-- No assumption of a fifth row, a turn or a negative scalar.
    The same joint tests give a complete constructive alternative. -/
theorem corner_alternative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ((∀ x y, Q x y → Q x x) ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∨
    (¬ Q d d ∧ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases corner_split r zero ee ff fe probe join both de df assoc with dd|h
  · have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) :=
      corner_thin r zero ee ff fe probe join both de df assoc dd ei ij
    have rows := corner_rows sym norm zero ee ff fe probe both de df thin
    exact .inl ⟨fun _ _ => corner_loops sym norm ee thin,rows,
      corner_boolean sym zero ee ff fe de df dd rows⟩
  exact .inr ⟨(corner_iff r zero ee ff fe probe join both de df assoc).mp h,h⟩

#print axioms corner_boolean
#print axioms corner_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
