import RHEchoMatch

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

/-- The comparison at the second mark gives the first mark.
    Only the first self-contact is required. -/
theorem echo_mark (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b) : PathTurn Q f e f e :=
  ⟨fe,fun _ _ pf qe _ => (incidence_match sym ee (normalize_axis sym p ee)).mp
    (echo_hits sym p (sym _ _ qe) pf)⟩

/-- A whole family of perpendicular outputs, without a turn or
    any displacement data. Pull a comparison back through its
    partner and transpose a single axial reading. -/
theorem echo_turn (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (fx : Contact.A Q f x) : ∃ u, Contact.A Q e u ∧ PathTurn Q f e x u := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have axis := normalize_axis sym p ee
  rcases echo_cases sym p ee x with z|⟨s,xs⟩
  · exact ⟨x,.inr (fun ⟨t,_,xt⟩ => z t xt),
      (incidence_turn sym ee axis).mp (blank_self sym z)⟩
  rcases echo_cases sym p ee f with blank|⟨t,ft⟩
  · exact (fe e (.inr (fun ⟨j,fj,_⟩ => blank j fj)) ee).elim
  obtain ⟨_,_,g,h⟩ := echo_move sym p ft fx xs
  obtain ⟨z,ez⟩ := g.1.1 e
  have along := frame_direction.mpr ((g.1.2.2 ez e).mp am_unit)
  obtain ⟨u,eu,m,_⟩ := raw_axis_total sym ee (echo_run sym p ee fe) along
    (.inl (fun _ => Iff.rfl))
  refine ⟨u,eu,?_,?_⟩
  · intro i xi
    exact echo_quiet sym p ee fe eu ((echo_line sym p ft fx xs i).mpr xi)
  intro y q yf qe _
  apply (incidence_match sym ee axis).mp
  have pull := raw_second (echo_hits sym p ee yf) (rb_shift_back (sc_swap sym g)) ez h
  have mid := raw_chain (raw_flip (raw_transpose sym m)) pull
  have same := (frame_directional sym).mpr (rb_shift_meet sym qe ee)
  intro A B pair i j ui yj
  have ei := (pair.1.2.2 ui e).mp eu
  have eq := same i ei
  exact (show Q i q ↔ Q i e from ⟨fun v => sym _ _ (eq.mp (sym _ _ v)),
    fun v => sym _ _ (eq.mpr (sym _ _ v))⟩).trans (mid A B pair i j ui yj)

#print axioms echo_mark
#print axioms echo_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
