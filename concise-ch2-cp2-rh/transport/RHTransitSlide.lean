import RHTransitRectangle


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

/-- In the reverse direction only, a slide provides a test of linkage.
    The two separations needed here use the same transverse direction. -/
theorem transit_keep (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ke : Q k e) (xy : Contact.Agree Q f x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    (∃ z, M x z ∧ SameRow Q z y) ↔ (∃ z, M a z ∧ SameRow Q z b) := by
  have ab : Contact.Agree Q f a b :=
    fun i fi => ((axis a).mpr ea i fi).trans ((axis b).mpr eb i fi).symm
  constructor
  · rintro ⟨w,xw,wy⟩
    obtain ⟨z,az⟩ := m.toParallel.total a
    have wz := table_agree sym m ke xw az xa
    have af := (frame_directional sym).mpr (m.along az)
    exact ⟨z,az,sep k ke
      ((frame_directional sym).mp (fun i fi => (af i fi).symm.trans (ab i fi)))
      ((frame_directional sym).mp (fun i ki =>
        (wz i ki).symm.trans ((wy i).trans (yb i ki))))⟩
  rintro ⟨z,az,zb⟩
  obtain ⟨w,xw⟩ := m.toParallel.total x
  have wz := table_agree sym m ke xw az xa
  have xf := (frame_directional sym).mpr (m.along xw)
  exact ⟨w,xw,sep k ke
    ((frame_directional sym).mp (fun i fi => (xf i fi).symm.trans (xy i fi)))
    ((frame_directional sym).mp (fun i ki =>
      (wz i ki).trans ((zb i).trans (yb i ki).symm)))⟩

/-- Three projections suffice. Read x at e as a. At a joint contact d,
    the second-axis b reads as a, while at e it reads as the blank.
    The same slide transports all three readings. -/
theorem transit_three (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (de : Q d e) (df : Q d f)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ou : M o u) (xy : M x y) : ProjectionLink Q e o u x y := by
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
  have base := transit_edge ff off ee side eo (stays eo ou) bo (table_agree sym m ee bv ou bo)
  have across := transit_edge ff off de side ea (stays ea az) ba (table_agree sym m de bv az ba)
  have last := transit_edge ff off ee ((frame_directional sym).mpr (m.along xy))
    ea (stays ea az) xa (table_agree sym m ee xy az xa)
  exact transit_join (transit_rev base) (transit_join across (transit_rev last))

#print axioms transit_keep
#print axioms transit_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
