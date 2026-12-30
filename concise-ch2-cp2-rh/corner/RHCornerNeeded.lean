import RHCornerInputs
import RHDiagCriterion
import RHNormalizeDense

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

/-- The selected solution forces the failure of universal self-contact.
    It also gives the two reading laws at every representative of the
    joint row, and all projections including blank references. -/
theorem corner_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ := diag_needed s
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have miss := corner_exclusive r zero ee ff fe probe both de df assoc ce dc
  refine ⟨r,ee,fun loops => miss (loops d e de),corner_project sym norm zero ee probe,
    join,cycle,f,ff,fe,both,?_⟩
  intro l le lf
  exact ⟨fun k a b ke h => corner_change sym norm both de df le lf (unit k a b ke h),
    fun a b z u v h i j => corner_change sym norm both de df le lf (assoc a b z u v
      (corner_change sym norm both le lf de df h) (corner_change sym norm both le lf de df i)
      (corner_change sym norm both le lf de df j))⟩

/-- Full classification under the common tests. The first case
    cannot be a solution at any mark. The second supplies its own
    witness of a contact whose initial point misses itself. -/
theorem corner_classify (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (((∀ x y, Q x y → Q x x) ∧
      ∃ f o d, Q f f ∧ (∀ t, ¬ Q o t) ∧ ¬ Q e f ∧ Q d e ∧ Q d f ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∧
      ¬ ∃ i K L, rax_solution Q i K L) ∨
    ((∃ x y, Q x y ∧ ¬ Q x x) ∧ (∃ K L, rax_solution Q e K L)) := by
  rcases corner_cases h with bad|good
  · refine .inl ⟨bad,?_⟩
    obtain ⟨_,_,_,d,_,_,_,de,df,_,table⟩ := bad
    have hit (x y : X) (xy : Q x y) : Q x d :=
      (table x d).mpr (((table x y).mp xy).elim
        (fun a => .inl ⟨a.1,de⟩) (fun a => .inr ⟨a.1,df⟩))
    exact normalize_exclude (fun x y i j xi yj => ⟨d,hit x i xi,hit y j yj⟩)
  have s := diag_criterion.mpr good
  obtain ⟨r,ee,probe,_,_,_,_,d,_,ff,zero,fe,both,de,df,ce,dc,_,assoc⟩ := good
  exact .inr ⟨⟨d,e,de,corner_exclusive r zero ee ff fe probe both de df assoc ce dc⟩,s.2⟩

#print axioms corner_needed
#print axioms corner_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
