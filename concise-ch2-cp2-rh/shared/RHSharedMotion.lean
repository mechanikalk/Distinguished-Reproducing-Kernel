import RHSharedVisible

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Only point recognition at a contact with e is used. Test
    that implication at the blank to exclude a silent diagonal. -/
theorem shared_diagonal (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (point : ∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) :
    ∀ k, Q k e → ¬ sx_quiet Q k k := by
  intro k ke quiet
  have same := (point k o ke).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),fun t kt =>
    ⟨fun hit => (zero t hit).elim,fun hit => ((spin_quiet sym).mp quiet t kt hit).elim⟩⟩
  exact zero e ((same e).mpr ke)

/-- Construct the global motion at the very same e and f. Its
    graph is exactly the local perpendicular test. Every output has
    a predecessor, and three applications give the inverse. -/
theorem shared_motion (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    (∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨sym,loop,reach,point,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  have one (x : X) : ∃ u, TestAt Q f e x u := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  have back (x u : X) := shared_reflect (x:=x) (u:=u) sym loop ff axis see total ej
  have roots := incidence_roots axis
  obtain ⟨run,_⟩ := cancel_start sym loop ff roots total one back
  obtain ⟨fe,_,_,_,eq⟩ := cancel_recover sym loop ff total forward one back run zero
    (shared_diagonal sym zero point)
  have small := (blank_flow sym).mpr (cancel_global sym loop run zero ff fe one back eq)
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq small
  have turn (x y : X) : TestAt Q f e x y ↔ PathTurn Q f e x y :=
    incidence_turn sym loop axis
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,(turn _ _).mp across,?_,eq,spin_blank sym loop run eq fe⟩
  · exact fun x => (rot.1.left x).imp (fun _ => (turn _ _).mp)
  · exact fun y => (rot.1.right y).imp (fun _ => (turn _ _).mp)
  · intro x y u v xu yv
    exact rot.1.edge ((turn _ _).mpr xu) ((turn _ _).mpr yv)
  · exact fun x y xy => rot.2 x y ((turn _ _).mpr xy)
  intro x y
  refine (turn x y).symm.trans ((blank_inverse sym loop ff roots eq small x y).trans ?_)
  exact exists_congr fun z => exists_congr fun u =>
    and_congr (turn y z) (and_congr (turn z u) (turn u x))

#print axioms shared_diagonal
#print axioms shared_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
