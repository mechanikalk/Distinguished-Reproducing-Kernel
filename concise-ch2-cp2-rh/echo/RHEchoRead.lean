import RHEchoAxes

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

/-- Agreement with any one live probe of the direction identifies
    the complete reading. -/
theorem echo_read (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((echo_line sym p ks kt (sym _ _ xt) i).mp ki)

/-- Transport a contact at k to the probe which reads x.
    Every axis meeting k can serve as the target. -/
theorem echo_project (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ki : Q k i)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases read with ⟨t,kt,xt⟩|miss
  · obtain ⟨_,_,q,h⟩ := echo_move sym p ki kt (sym _ _ xt)
    obtain ⟨a,ia⟩ := q.2.1.1 i
    exact ⟨a,frame_direction.mpr ((q.2.1.2.2 ia i).mp am_unit),
      echo_read sym p ki kt xt (sym _ _ ((q.2.2 h ia).mp ki))⟩
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩

/-- No distinguished unit is needed for projection onto one's
    own direction. -/
theorem echo_self (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (ks : Q k s)
    (read : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,dir,_⟩ := normalize_target sym p ks
  obtain ⟨a,va,xa⟩ := echo_project sym p zero kv read
  exact ⟨a,local_incidence ((dir a).mpr (local_incidence va)),xa⟩

#print axioms echo_read
#print axioms echo_project
#print axioms echo_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
