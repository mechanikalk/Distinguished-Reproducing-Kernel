import RHReportResolve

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


/-- The boxed rule already follows from pointwise double negation
    of the old requirement. Symmetry is used only to reverse a hit. -/
theorem report_weak_point (sym : ∀ x y, Q x y → Q y x)
    (weak : ∀ k t x, Q k t → ¬ ¬ (∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))) : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have blank (j : X) (kj : Q k j) : False := by
    apply weak k j j kj
    rintro ⟨v,kv,_,vk⟩
    have hit := sym _ _ (vk kj)
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨j,kj,_⟩ => blank j kj))

/-- A disjoint pair equalized at a live reference must receive a
    silent report there. A live report would give both rows a hit. -/
theorem report_hole (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (weak : ∀ k t x, Q k t → ¬ ¬ (∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)))
    (kt : Q k t) (same : Contact.Agree Q k x y) (off : ¬ ∃ i, Q x i ∧ Q y i)
    (kv : Contact.A Q k v) (read : Contact.Agree Q k x v) :
    ∀ s, ¬ Q v s := by
  intro s vs
  apply weak v s s vs
  rintro ⟨i,vi,_,hit⟩
  have ki := (report_direction sym gap kt kv vs i).mpr vi
  have xi := (read i ki).mpr (sym _ _ (hit vs))
  exact off ⟨i,xi,(same i ki).mp xi⟩

/-- Precisely characterize pointwise irrefutability of reports.
    No appeal to excluded middle and no claim of a simultaneous
    family of representatives occur in this equivalence. -/
theorem report_boundary (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (xi : Q x i) (miss : ¬ Q x x) :
    (∀ k t x, Q k t → ¬ ¬ (∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧ ¬ ¬ (∃ o, ∀ t, ¬ Q o t) := by
  constructor
  · intro weak
    refine ⟨report_weak_point sym weak,?_⟩
    intro no
    apply weak x i i xi
    rintro ⟨y,xy,_,hit⟩
    rcases xy with row|off
    · exact miss ((row x).mp (hit xi))
    obtain ⟨k,t,kt,same⟩ := eq x y
    apply weak k t x kt
    rintro ⟨v,kv,read,_⟩
    exact no ⟨v,report_hole sym gap weak kt same off kv read⟩
  rintro ⟨point,existsZero⟩ k t y _ no
  apply existsZero
  rintro ⟨o,z⟩
  exact report_possible sym gap point z k y no

/-- The only information about a silent reading required by the
    local test is that the state contains an actual blank. -/
theorem report_null (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (xi : Q x i) (miss : ¬ Q x x) :
    ∃ o, ∀ t, ¬ Q o t := by
  obtain ⟨y,xy,hit⟩ := report_internal (cancel_fixed point) resolve xi
  rcases xy with row|off
  · exact (miss ((row x).mp (sym _ _ hit))).elim
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩

#print axioms report_weak_point
#print axioms report_hole
#print axioms report_boundary
#print axioms report_null
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
