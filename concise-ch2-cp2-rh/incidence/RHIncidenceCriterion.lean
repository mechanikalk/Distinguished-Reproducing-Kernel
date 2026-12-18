import RHIncidenceBlank
import RHShearTables
import RHCancelDatum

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

/-- All diagonal contacts of a normalized solution regenerate
    their directions using point paths. -/
theorem incidence_all (s : rax_solution Q e K L) (loop : Q e e) (i : X) (ii : Q i i) :
    ∀ x, Contact.A Q i x ↔ PathAxis Q i x := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨units,_⟩ := shear_tables (shear_supply w loop) (.inl (cancel_point s))
  obtain ⟨_,_,r⟩ := (units i).mpr ii
  exact incidence_axis r ii

/-- First-order characterization in the contact relation. All the
    quantifiers on the right range over points. No function or
    relation witness is supplied. Both tests use the same f. -/
theorem incidence_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ (∀ x, Contact.A Q e x ↔ PathAxis Q e x) ∧
    ∃ f, Q f f ∧ (∀ x, Contact.A Q f x ↔ PathAxis Q f x) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  constructor
  · rintro ⟨loop,K,L,s⟩
    obtain ⟨point,sym,_,_,f,ff,total,forward,one,_⟩ :=
      cancel_criterion.mp ⟨loop,K,L,s⟩
    have axis := incidence_axis s loop
    refine ⟨point,sym,loop,axis,f,ff,incidence_all s loop f ff,?_,forward⟩
    intro x
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,xv⟩ := one x
    exact ⟨u,v,xu,(incidence_turn sym loop (fun i => (axis i).mp)).mp xv⟩
  rintro ⟨point,sym,loop,left,f,ff,right,each,forward⟩
  have axis := fun i => (left i).mp
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,j,_,ej⟩ := each e
  refine cancel_criterion.mpr ⟨point,sym,loop,incidence_roots axis,
    f,ff,total,forward,?_,fun _ _ => incidence_reflect sym loop ff axis
      (fun i => (right i).mp) total ej⟩
  intro x
  obtain ⟨_,v,_,xv⟩ := each x
  exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩

/-- Restoring the old inputs is a consequence of the point tests.
    Only literal naming on the marked axis is required for the
    implication concerning the archived datum. -/
theorem incidence_restore (h : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ (∀ x, Contact.A Q e x ↔ PathAxis Q e x) ∧
    ∃ f, Q f f ∧ (∀ x, Contact.A Q f x ↔ PathAxis Q f x) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    (∀ k, Q k k → ∀ x, Contact.A Q k x ↔ PathAxis Q k x) ∧
    (∀ x y u v, Contact.Match Q x y u v ↔ PathMatch Q e x y u v) ∧
    (∃ f, hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
      ∀ x y, PathTurn Q f e x y ↔
        ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (DistinctAxis Q e → Concise.ContactInput.datum Q) := by
  obtain ⟨loop,K,L,s⟩ := incidence_criterion.mpr h
  obtain ⟨cells,f,ff,step,point⟩ := recovery_tests.mp ⟨loop,K,L,s⟩
  obtain ⟨rot,fe,inv,_⟩ := recovery_motion cells ff step point
  have sym := h.2.1
  have axis := fun i => (incidence_axis s loop i).mp
  have eq {x u : X} : TestAt Q f e x u ↔ PathTurn Q f e x u :=
    incidence_turn sym loop axis
  refine ⟨incidence_all s loop,fun _ _ _ _ => incidence_match sym loop axis,
    ⟨f,⟨⟨?_,?_,?_⟩,fun _ _ h => rot.2 _ _ (eq.mpr h)⟩,eq.mp fe,?_⟩,
    fun pin => hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩⟩
  · exact fun x => (rot.1.left x).imp (fun _ => eq.mp)
  · exact fun x => (rot.1.right x).imp (fun _ => eq.mp)
  · exact fun h k => rot.1.edge (eq.mpr h) (eq.mpr k)
  exact fun x y => eq.symm.trans ((inv x y).trans
    (exists_congr fun _ => exists_congr fun _ => and_congr eq (and_congr eq eq)))

#print axioms incidence_all
#print axioms incidence_criterion
#print axioms incidence_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
