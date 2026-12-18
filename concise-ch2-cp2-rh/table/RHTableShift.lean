import RHTableSplit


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


theorem table_agree (sym : ∀ x y, Q x y → Q y x)
    (m : Slide Q f M) (ke : Q k e) (xu : M x u) (yv : M y v)
    (same : Contact.Agree Q k x y) : Contact.Agree Q k u v :=
  (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ke) xu yv).mp ((frame_directional sym).mp same))

/-- Any two points with a common transverse reading are connected by
    one of the slides recovered from the marked solution. -/
theorem table_move (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (slide : Slide Q f T)
    (oe : T o e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (tp : Contact.Agree Q f t p) : ∃ M, Slide Q f M ∧ M t p := by
  have run := ((raw_whole sym ee).mp whole).1
  obtain ⟨a,ea,ta⟩ := raw_projection sym ee whole t
  obtain ⟨b,eb,pb⟩ := raw_projection sym ee whole p
  obtain ⟨_,A,ma,oa,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
  obtain ⟨_,B,mb,ob,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) o
  have n := axis_slide_chain (axis_slide_back ma) mb
  obtain ⟨w,h⟩ := n.toParallel.total t
  have same := table_agree sym n ee h (show ∃ y, A y a ∧ B y b from ⟨o,oa,ob⟩) ta
  have keep := (frame_directional sym).mpr (n.along h)
  have row := both w p (fun i ei => (same i ei).trans (pb i ei).symm)
    (fun i fi => (keep i fi).symm.trans (tp i fi))
  exact ⟨_,axis_slide_sat n,w,h,row⟩

/-- Transfer a matching comparison through one slide, using its value on
    the marked axis as the shared witness. -/
theorem table_carry (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (de : Q d e) (ke : Q k e) (tp : M t p) (xy : M x y)
    (dt : Contact.Match Q d t k x) : Contact.Match Q d p k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,h⟩ := total d t
  have kx := raw_of_match sym ee run h.1 (raw_chain (raw_flip dt) h.2.1)
  obtain ⟨b,ab⟩ := m.toParallel.total a
  have keep := (frame_directional sym).mpr (m.along ab)
  have eb := (axis b).mp (fun i fi => (keep i fi).symm.trans ((axis a).mpr h.1 i fi))
  have dp := (tag d p b de).mpr ⟨eb,table_agree sym m de tp ab ((tag d t a de).mp h).2⟩
  have ky := (tag k y b ke).mpr ⟨eb,table_agree sym m ke xy ab ((tag k x a ke).mp kx).2⟩
  exact raw_chain dp.2.1 (raw_flip ky.2.1)

#print axioms table_agree
#print axioms table_move
#print axioms table_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
