import RHIncidenceAxis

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

/-- Two uses of a returning path realize any live name on (4).
    A bare name, including a repeated one, suffices. -/
theorem incidence_reach (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H e x := by
  rcases (incidence_roots axis x).mp ex with z|⟨H,G,u,p,eu,ux⟩
  · exact .inl z
  have q := repeat_paired.mp p
  exact .inr ⟨_,_,repeat_paired.mpr (sc_join q q),u,eu,ux⟩

/-- Coverage follows already from applying the direction test to
    the mark itself. -/
theorem incidence_routes (loop : Q e e) (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, ContactPath Q e e x x := by
  rcases axis e (.inl (fun _ => Iff.rfl)) with z|⟨_,_,r,_⟩
  · exact (z e loop).elim
  intro x
  obtain ⟨_,_,h,_⟩ := r.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h

/-- Every image of the mark having a local path extends to a pair
    returning the entire table. No global motion is an input. -/
theorem incidence_extend (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  rcases incidence_reach axis ((ea.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨H,G,p,hit⟩
  · rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact (zero e loop).elim
    exact (z s h).elim
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr (incidence_pair sym (incidence_routes loop axis) p hit eb)⟩

/-- Coverage and extension have distinct suppliers before and after
    constructing the solution. The same path test applies to both. -/
theorem incidence_compare (all : ∀ i, ContactPath Q e e i i)
    (extend : ∀ a, ContactPath Q e a e a → ∃ b, PathReturn Q e a b) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v := by
  constructor
  · intro h a i j ea xi uj
    obtain ⟨_,r⟩ := extend a ea
    exact h _ _ (incidence_return.mp r) i j xi uj
  intro h H G p i j xi uj
  obtain ⟨a,ea⟩ := p.1.1 e
  exact h a i j (incidence_lift p ea ea (all e))
    (incidence_lift p ea xi (all x)) (incidence_lift p ea uj (all u))

/-- Comparison by all paired changes is equivalent to comparison
    by point paths. The proof uses only symmetry and the direction
    test at a diagonal contact, before the local step or point law. -/
theorem incidence_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_routes loop axis) (fun _ => incidence_extend sym loop axis)

theorem incidence_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    TestAt Q f e x u ↔ PathTurn Q f e x u := by
  constructor
  · exact fun h => ⟨(spin_quiet sym).mp h.1,fun p q pf qe silent =>
      (incidence_match sym loop axis).mp (h.2 p q pf qe ((spin_quiet sym).mpr silent))⟩
  exact fun h => ⟨(spin_quiet sym).mpr h.1,fun p q pf qe silent =>
    (incidence_match sym loop axis).mpr (h.2 p q pf qe ((spin_quiet sym).mp silent))⟩

#print axioms incidence_reach
#print axioms incidence_routes
#print axioms incidence_extend
#print axioms incidence_compare
#print axioms incidence_match
#print axioms incidence_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
