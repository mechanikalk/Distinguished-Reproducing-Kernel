import RHCornerTransport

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

/-- A reading represented within its own direction answers the
    contact search. Orthogonal readings supply a blank row. -/
theorem corner_search (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) :
    (∃ o, Origin Q o) ∧
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
  constructor
  · obtain ⟨o,fo,eo⟩ := project f e
    refine ⟨o,?_⟩
    intro t ot
    obtain ⟨v,ov,dir,_⟩ := normalize_target sym norm ot
    have fv := (dir f).mp fo
    exact fe v fv ((eo v fv).mpr ov)
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym norm ee a with z|⟨s,as'⟩
  · exact .inr (fun t kt h => z t ((xa t kt).mp h))
  obtain ⟨t,at',dir,_⟩ := normalize_target sym norm as'
  have kt := (dir k).mp ka
  exact .inl ⟨t,kt,(xa t kt).mpr at'⟩

theorem corner_project (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (k x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  rcases echo_cases sym norm ee k with empty|⟨i,ki⟩
  · have kx : Contact.A Q k x := .inr (fun h => Exists.elim h (fun t g => empty t g.1))
    exact ⟨x,kx,fun _ _ => Iff.rfl⟩
  exact echo_self sym norm zero ki (probe k x)

/-- Joint contact is a derived row and either representative
    gives precisely the same reading relation. -/
theorem corner_joint (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨d,ed,fd⟩ := join e f (echo_off sym norm ee fe
    (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) ee ff)
  exact ⟨d,sym _ _ ed,sym _ _ fd⟩

theorem corner_change (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) (ke : Q k e) (kf : Q k f)
    (h : CrossReading Q e f d a b c) : CrossReading Q e f k a b c := by
  have dk := echo_line sym norm de (.inl (local_corner sym both ke kf de df)) ke
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,ft,fun u ku => tb u ((dk u).mpr ku),xa,xt,
    fun u ku => xc u ((dk u).mpr ku)⟩

#print axioms corner_search
#print axioms corner_project
#print axioms corner_joint
#print axioms corner_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
