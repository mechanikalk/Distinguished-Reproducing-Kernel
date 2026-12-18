import RHReportDirection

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


/-- If the direction has a contact with x, it suffices to
    find one internal contact of that test to report x. -/
theorem report_hit (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t)
    (ks : Contact.A Q k s) (xs : Q x s) (sv : Contact.A Q s v) (hit : Q s v) :
    Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  have same := report_agree sym gap kt ks xs (sym _ _ hit)
  exact ⟨(report_direction sym gap kt ks (sym _ _ xs) v).mpr sv,same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩

/-- Under point recognition, a direction silent on itself is blank.
    No reciprocity or path assumption is needed. -/
theorem report_silent (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (zero : ∀ t, ¬ Q o t) (none : ∀ i, Contact.A Q k i → ¬ Q k i) :
    ∀ t, ¬ Q k t := by
  have eq : Contact.Agree Q k o k :=
    fun i ki => ⟨fun h => (zero i h).elim,fun h => (none i ki h).elim⟩
  have ok := (point k o).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),eq⟩
  exact fun t kt => zero t ((ok t).mpr kt)

/-- A failed positive report would make the test silent on itself.
    Failure at a silent reading contradicts the blank report. This
    statement is pointwise and does not eliminate double negation. -/
theorem report_possible (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (zero : ∀ t, ¬ Q o t) (k x : X) : ¬ ¬ (∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) := by
  intro no
  have miss (s : X) (ks : Contact.A Q k s) (xs : Q x s) : False := by
    have off (t : X) (kt : Q k t) : False := by
      apply report_silent point zero _ x (sym _ _ xs)
      exact fun v sv hit => no ⟨v,report_hit sym gap kt ks xs sv hit⟩
    exact no ⟨x,.inr (fun ⟨i,ki,_⟩ => off i ki),fun _ _ => Iff.rfl,sym _ _⟩
  exact no ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),
    fun i ki => ⟨fun h => (miss i ki h).elim,fun h => (zero i h).elim⟩,
    fun h => (miss k (.inl am_refl) (sym _ _ h)).elim⟩

/-- Recognition gives unconditional uniqueness on a live direction.
    Existence up to double negation follows from the blank. -/
theorem report_possible_unique (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (zero : ∀ t, ¬ Q o t) (kt : Q k t) (x : X) : ¬ ¬ (∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) ∧
      ∀ w, Contact.A Q k w → Contact.Agree Q k x w → Contact.Row Q w v) := by
  intro no
  apply report_possible sym gap point zero k x
  rintro ⟨v,kv,xv,back⟩
  exact no ⟨v,kv,xv,back,fun w kw xw =>
    report_unique sym gap point kt kw kv (fun i ki => (xw i ki).symm.trans (xv i ki))⟩

#print axioms report_hit
#print axioms report_silent
#print axioms report_possible
#print axioms report_possible_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
