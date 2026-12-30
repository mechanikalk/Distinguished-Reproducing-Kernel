import RHReadingBlank
import RHContactSeed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M : X → X → Prop}
variable {e f o x y : X}

/-- A representative decides whether this row has any contact
    on the marked direction. The paired change supplies a witness. -/
theorem reading_available (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (read : ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    (∃ t, Contact.A Q e t ∧ Q x t) ∨ ¬ ∃ t, Contact.A Q e t ∧ Q x t := by
  obtain ⟨a,ea,xa⟩ := read
  rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
  · exact .inr (fun ⟨t,et,xt⟩ => zero t ((xa t et).mp xt))
  obtain ⟨t,ht⟩ := p.2.1.1 e
  have et := frame_direction.mpr ((p.2.1.2.2 ht e).mp am_unit)
  exact .inl ⟨t,et,(xa t et).mpr ((p.2.2 h ht).mp loop)⟩

/-- A positive answer gives the representative by reproduction.
    For a negative answer the blank already has the required reading. -/
theorem reading_witness (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (answer : (∃ t, Contact.A Q e t ∧ Q x t) ∨ ¬ ∃ t, Contact.A Q e t ∧ Q x t) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  rcases answer with ⟨t,et,xt⟩|miss
  · exact reading_hit sym loop run et xt
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun t et =>
    ⟨fun h => (miss ⟨t,et,h⟩).elim,fun h => (zero t h).elim⟩⟩

/-- Without the decision, a refutation at any specified row still
    leads to a contradiction. This does not extract a representative. -/
theorem reading_double (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (x : X) :
    ¬ ¬ ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro no
  have miss : ¬ ∃ t, Contact.A Q e t ∧ Q x t :=
    fun ⟨_,et,xt⟩ => no (reading_hit sym loop run et xt)
  exact no (reading_witness sym loop run zero (.inr miss))

/-- The directional hypotheses that give this pointwise statement
    require neither an initial blank nor the placement test. -/
theorem reading_double_at (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (x : X) :
    ¬ ¬ ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨_,zero⟩ := reading_blank sym loop rot fe run both m fy ye
  exact reading_double sym loop run zero x

/-- Replace the entire representative requirement by the decision
    whether any marked test is hit. No representative or blank is given. -/
theorem reading_direction_tests : DirectionTests Q e ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Contact.Reproduce Q e ∧
    (∀ x, (∃ t, Contact.A Q e t ∧ Q x t) ∨ ¬ ∃ t, Contact.A Q e t ∧ Q x t) ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
      ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
        U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t := by
  constructor
  · rintro ⟨sym,loop,run,read,rest⟩
    exact ⟨sym,loop,run,fun x => reading_available sym loop run (read x),rest⟩
  rintro ⟨sym,loop,run,answer,rest⟩
  refine ⟨sym,loop,run,?_,rest⟩
  obtain ⟨_,_,_,_,tr,fe,ej,jj,quiet,both,⟨_,_,m,fy,ye⟩,_⟩ := rest
  have off : ¬ ∀ y, Contact.A Q e y := fun all => quiet _ _ fe e (all _) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨_,zero⟩ := reading_blank sym loop rot fe run both m fy ye
  exact fun x => reading_witness sym loop run zero (answer x)

#print axioms reading_available
#print axioms reading_witness
#print axioms reading_double
#print axioms reading_double_at
#print axioms reading_direction_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
