import RHEchoPair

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

/-- Two live points on one direction have exactly the same
    directions. This includes repeated names. -/
theorem echo_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∀ i, Contact.A Q e i ↔ Contact.A Q x i := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := (normalize_direction sym p et xs).mp ex
  exact fun i => ⟨fun h => local_incidence ((d i).mp (local_incidence h)),
    fun h => local_incidence ((d i).mpr (local_incidence h))⟩

/-- The one comparison at e forces every point on the first
    direction to be silent on the entire second direction. -/
theorem echo_quiet (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨_,_,q,h⟩ := echo_move sym p et ea ab
  obtain ⟨i,ib⟩ := q.2.1.2.1 b
  exact fe i (frame_direction.mpr ((q.2.1.2.2 ib f).mpr (frame_direction.mp fb))) ((q.2.2 h ib).mpr ab)

/-- A live point of one direction is outside the other. -/
theorem echo_off (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,dir,_⟩ := normalize_target sym p as'
  have bf := (echo_line sym p as' ab bu f).mpr (local_incidence fb)
  exact echo_quiet sym p et fe ea ((dir f).mp (local_incidence bf)) av

#print axioms echo_line
#print axioms echo_quiet
#print axioms echo_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
