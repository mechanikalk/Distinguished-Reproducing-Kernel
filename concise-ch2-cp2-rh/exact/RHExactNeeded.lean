import RHExactConverse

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


/-- The earlier conditions, before selection, already give the
    same composition law at every joint contact. -/
theorem exact_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  have rule := exact_reading r zero ee perp probe join both de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu uv
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eu' := silence_transfer r ee perp probe de df unit le (go eu)
  exact exact_transfer r zero ee perp probe join both de df unit fg le lg
    (rule k a b z u v ke (go az) eu' (go uv))

/-- Recover all comparison conditions at the original unit. -/
theorem exact_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  have common := silence_mutual ⟨r,ee,tests⟩
  have uniform := exact_uniform common
  obtain ⟨_,_,project,_,cycle,_⟩ := common
  have cells := (exact_cells ee).mpr ⟨r,(diag_products r ee).mpr cycle,project⟩
  obtain ⟨_,_,_,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨ee,⟨_,e,ra_origin w e⟩,cells,exact_equalize w,uniform⟩

#print axioms exact_uniform
#print axioms exact_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
