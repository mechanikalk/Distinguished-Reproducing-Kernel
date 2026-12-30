import RHLiveOrder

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


theorem live_graph_search (sym : ∀ x y, Q x y → Q y x)
    (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (ee : Q e e) (gap : ∀ x, Q x x → ∃ y, Q y y ∧ ¬ Q x y) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y := by
  intro x y
  rcases casesQ x with zx|xx
  · rcases casesQ y with zy|yy
    · exact ⟨e,e,ee,fun i _ => ⟨fun h => (zx i h).elim,fun h => (zy i h).elim⟩⟩
    obtain ⟨k,kk,yk⟩ := gap y yy
    exact ⟨k,k,kk,live_graph_read sym casesQ meet kk
      ⟨fun h => (zx k h).elim,fun h => (yk h).elim⟩⟩
  rcases casesQ y with zy|yy
  · obtain ⟨k,kk,xk⟩ := gap x xx
    exact ⟨k,k,kk,live_graph_read sym casesQ meet kk
      ⟨fun h => (xk h).elim,fun h => (zy k h).elim⟩⟩
  obtain ⟨k,xk,yk⟩ := meet x y xx yy
  have kk := (casesQ k).resolve_left (fun h => h x (sym _ _ xk))
  exact ⟨k,k,kk,live_graph_read sym casesQ meet kk ⟨fun _ => yk,fun _ => xk⟩⟩

/-- Six points suffice to separate the two notions of nontriviality.
    A triangle e,a,b and an edge f,g carry loops. Add a-f and b-g,
    and one isolated blank. -/
theorem live_six :
    ∃ (Q : (Bool × Sum Bool Unit) → (Bool × Sum Bool Unit) → Prop) (e : Bool × Sum Bool Unit),
    (Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) ∧
    (∀ x y, Q x y → Q x x) ∧ (¬ ∃ K L, rax_solution Q e K L) ∧
    ¬ (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) := by
  let o : Bool × Sum Bool Unit := (false,.inr ())
  let e : Bool × Sum Bool Unit := (true,.inr ())
  let a : Bool × Sum Bool Unit := (true,.inl false)
  let b : Bool × Sum Bool Unit := (true,.inl true)
  let f : Bool × Sum Bool Unit := (false,.inl false)
  let g : Bool × Sum Bool Unit := (false,.inl true)
  let hit := fun x y : Bool × Sum Bool Unit =>
    let linked := fun same : Bool =>
      Sum.casesOn (motive:=fun _ => Bool) x.2
        (fun i => Sum.casesOn (motive:=fun _ => Bool) y.2
          (fun j => cond same (!(Bool.xor i j)) true) (fun _ => false))
        (fun _ => false)
    cond x.1 (cond y.1 true (linked true)) (cond y.1 (linked true) (linked false))
  let Q := fun x y => hit x y = true
  have cases6 (x : Bool × Sum Bool Unit) : x=o ∨ x=e ∨ x=a ∨ x=b ∨ x=f ∨ x=g := by
    rcases x with ⟨b,i⟩
    cases i with
    | inr u =>
      cases b
      · exact .inl rfl
      · exact .inr (.inl rfl)
    | inl j =>
      cases b <;> cases j
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
  have zero : Origin Q o := by
    intro x
    rcases cases6 x with rfl|rfl|rfl|rfl|rfl|rfl <;> intro h <;> cases h
  have sym (x y) (h : Q x y) : Q y x := by
    rcases cases6 x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases cases6 y with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | cases h
  have casesQ (x : Bool × Sum Bool Unit) : Origin Q x ∨ Q x x := by
    rcases cases6 x with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inr rfl | exact .inl zero
  have meet (x y) (xx : Q x x) (yy : Q y y) : ∃ t, Q x t ∧ Q y t := by
    rcases cases6 x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases cases6 y with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact ⟨e,rfl,rfl⟩ | exact ⟨a,rfl,rfl⟩ | exact ⟨b,rfl,rfl⟩ |
        exact ⟨f,rfl,rfl⟩ | exact ⟨g,rfl,rfl⟩ | exact (zero o xx).elim | exact (zero o yy).elim
  have gap (x) (xx : Q x x) : ∃ y, Q y y ∧ ¬ Q x y := by
    rcases cases6 x with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (zero o xx).elim
    · exact ⟨f,rfl,fun h => by cases h⟩
    · exact ⟨g,rfl,fun h => by cases h⟩
    · exact ⟨f,rfl,fun h => by cases h⟩
    · exact ⟨e,rfl,fun h => by cases h⟩
    · exact ⟨e,rfl,fun h => by cases h⟩
  have clique (i j) (ie : Q i e) (je : Q j e) : Q i j := by
    rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases cases6 j with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (cases ie <;> cases je)
  have dec (x y) : Q x y ∨ ¬ Q x y := by
    change hit x y = true ∨ ¬ hit x y = true
    cases hit x y with
    | false => exact .inr (fun h => by cases h)
    | true => exact .inl rfl
  have ee : Q e e := rfl
  have cells := live_graph_cells sym casesQ meet zero dec
  have law := live_graph_order sym casesQ meet ee clique
  have loops (x y) (xy : Q x y) := (casesQ x).resolve_left (fun h => h y xy)
  have bad (s : ∃ K L, rax_solution Q e K L) : False := by
    obtain ⟨x,y,xy,miss⟩ := (live_needed ⟨ee,s⟩).2.1
    exact miss (loops x y xy)
  exact ⟨Q,e,⟨ee,⟨o,e,zero e⟩,cells,live_graph_search sym casesQ meet ee gap,law⟩,
    loops,bad,fun test => bad (probe_criterion.mpr ⟨ee,⟨o,e,zero e⟩,cells,test,law⟩).2⟩

#print axioms live_graph_search
#print axioms live_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
