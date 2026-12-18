import RHPointLawForward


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
/-- Three projections suffice. Read x at e as a. At a joint contact d,
    the second-axis b reads as a, while at e it reads as the blank.
    The same slide transports all three readings. -/
theorem pointlaw_three (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (de : Q d e) (df : Q d f)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ou : M o u) (xy : M x y) : ThreeProjections Q u o y x := by
  have run := ((raw_whole sym ee).mp whole).1
  have ff := (rot.1.edge fe fe).mpr ee
  have off (i : X) (ei : Contact.A Q e i) : ¬ Q f i :=
    hs_perp_line rot fe (frame_direction.mp ei)
  obtain ⟨a,ea,xa⟩ := raw_projection sym ee whole x
  obtain ⟨b,_,ab,silent⟩ := local_balance sym ee rot fe run de df ea
  obtain ⟨z,az⟩ := m.toParallel.total a
  obtain ⟨v,bv⟩ := m.toParallel.total b
  have stays {p q : X} (ep : Contact.A Q e p) (pq : M p q) : Contact.A Q e q :=
    (axis q).mp (fun i fi => (((frame_directional sym).mpr (m.along pq)) i fi).symm.trans
      ((axis p).mpr ep i fi))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have bo : Contact.Agree Q e b o := (frame_directional sym).mpr (fun i ei =>
    ⟨fun h => (silent i ei h).elim,fun h => (zero i h).elim⟩)
  have ba : Contact.Agree Q d b a := fun i di => ((frame_directional sym).mpr ab i di).symm
  have side := (frame_directional sym).mpr (m.along bv)
  have flip {p q : X} (ag : Contact.Agree Q f p q) : Contact.Agree Q f q p :=
    fun i fi => (ag i fi).symm
  exact ⟨v,b,z,a,⟨e,f,f,e,ee,ff,off,ee,flip side,stays eo ou,eo,
    table_agree sym m ee bv ou bo,bo⟩,
    ⟨e,f,f,d,ee,ff,off,de,flip side,stays ea az,ea,table_agree sym m de bv az ba,ba⟩,
    ⟨e,f,f,e,ee,ff,off,ee,flip ((frame_directional sym).mpr (m.along xy)),
      stays ea az,ea,table_agree sym m ee xy az xa,xa⟩⟩

#print axioms pointlaw_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
