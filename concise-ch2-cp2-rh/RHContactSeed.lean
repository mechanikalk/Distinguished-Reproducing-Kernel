import RHContactReverse
import RHContactCriterion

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Every reading at the mark has a representative along it.
    The transverse reading therefore supplies the blank. -/
theorem contact_empty (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (read : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    ∃ o, Origin Q o := by
  obtain ⟨o,eo,fo⟩ := read f
  refine ⟨o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with blank|⟨_,_,p,h⟩
  · exact blank
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 ev e).mp am_unit
  have ov := (p.2.2 h ev).mp loop
  exact (hs_perp_line rot fe along ((fo v (frame_direction.mpr along)).mpr ov)).elim

/-- A single hit after changing the transverse mark determines
    where the blank goes. No particular name of the blank is fixed. -/
theorem contact_land (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (ou : M o u) :
    SameRow Q u e := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ue := (m.2.1 ne fy ou fo e (.inl rfl)).mp ye
  exact contact_equal sym loop rot fe both
    (fun t ft ut => zero t ((m.2.2 ou t ft).mpr ut)) ue

/-- Precisely the tests used on contacts before reconstructing a
    solution. This definition mentions no sum, multiplication,
    evaluator, table, slide, inverse, turn period or exponent. -/
def DirectionTests (Q : X → X → Prop) (e : X) :=
  (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Contact.Reproduce Q e ∧
  (∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) ∧
  ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
    (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t

theorem contact_frame (h : DirectionTests Q e) :
    ∃ o f R N, hs_frame_input Q e o f R N := by
  obtain ⟨sym,loop,run,read,_,_,f,_,tr,fe,ej,jj,quiet,both,⟨_,_,m,fy,ye⟩,place⟩ := h
  have off : ¬ ∀ y, Contact.A Q e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run read
  have cover := contact_cover sym loop zero rot fe run both
    (fun x => (read x).imp (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩))
  have turn := contact_place sym loop rot fe run cover place
  obtain ⟨u,ou⟩ := m.1 o
  have row := contact_land sym loop zero rot fe both m fy ye ou
  exact contact_forward_frame sym loop zero rot fe run cover turn
    (contact_saturate m) ⟨u,ou,row⟩

#print axioms contact_empty
#print axioms contact_land
#print axioms DirectionTests
#print axioms contact_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
