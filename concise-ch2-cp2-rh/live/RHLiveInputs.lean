import RHLiveDirection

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


/-- Obtain the blank and one live silent reference before using
    composition. The reference is not required to be a unit. -/
theorem live_start (ee : Q e e) (miss : ¬ Q x y)
    (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    ∃ o f s, Origin Q o ∧ Q f s ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
      (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := probe_blank sym p ee project eq miss
  obtain ⟨f,s,fs,same⟩ := eq e o
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  exact ⟨r,comm,project,o,f,s,zero,fs,fe,(corner_search sym p ee fe project).2⟩

/-- The two-way law supplies the second direction, both required
    reading identities and constructive common contacts. -/
theorem live_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨ee,⟨x,y,xy,miss⟩,cells,eq,law⟩ := h
  have change (all : ∀ a b, Q a b → Q a a) := miss (all x y xy)
  obtain ⟨r,comm,project,o,f,s,zero,fs,fe,probe⟩ := live_start ee miss cells eq
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) :=
    echo_quiet sym p ee fe eb (.inl am_refl) (sym _ _ fb)
  have test := live_test r zero ee probe change law eq
  have orth := probe_line sym p ee cells test fs quiet
  obtain ⟨d,de,df⟩ := live_joint sym p ee eq probe fs orth
  have unit (l : X) (le : Q l e) (lf : Q l f) := exact_unit zero fe (fun i => (orth i).mp)
    (fun k a b z u v ke az eu => (law f l quiet le lf k a b z u v ke az eu).mp)
  have both := silence_separate r zero ee probe orth df (unit d de df)
    (live_unique sym p zero ee fe (law f d quiet de df))
  exact ⟨r,ee,project,live_contacts r zero ee probe change law eq quiet de df both,(diag_products r ee).mp comm,
    f,silence_perp r zero ee fs fe probe both,
    fun l le lf => ⟨unit l le lf,fun a b z u v az eu =>
      (law f l quiet le lf l a b z u v le az eu).mpr⟩⟩

/-- Both motion outputs and preservation precede kernel selection. -/
theorem live_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,tests⟩ := silence_supply (live_supply h)
  obtain ⟨x,y,xy,miss⟩ := h.2.1
  exact corner_inputs ⟨r,ee,fun all => miss (all x y xy),tests⟩

/-- Obtain all three tests back from a normalized solution. -/
theorem live_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have hit := (exact_supply (exact_needed s)).1
  obtain ⟨ee,_,cells,same,law⟩ := probe_needed s
  refine ⟨ee,hit,cells,?_,law⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := same x y
  exact ⟨k,t,kt,xy⟩

#print axioms live_start
#print axioms live_supply
#print axioms live_inputs
#print axioms live_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
