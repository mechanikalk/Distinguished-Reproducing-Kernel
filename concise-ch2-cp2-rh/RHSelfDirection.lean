import RHLocalDirections
import RHContactRadial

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


/-- A point tested in its own direction must still be identifiable.
    With a blank present, the only obstruction is a row with contacts
    all of which disappear from its own direction. -/
theorem self_point_iff (zero : Origin Q o) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k, (∀ t, Contact.A Q k t → ¬ Q k t) → Origin Q k := by
  constructor
  · intro point k miss
    have ko : Contact.A Q k o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
    have row := (point k o).mpr ⟨ko,fun t kt =>
      ⟨fun h => (zero t h).elim,fun h => (miss t kt h).elim⟩⟩
    exact fun t kt => zero t ((row t).mpr kt)
  intro reflect k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨r|apart,same⟩
  · exact r
  have z := reflect k (fun t kt hit => apart ⟨t,hit,(same t kt).mpr hit⟩)
  exact fun t => same t (.inr fun ⟨u,ku,_⟩ => z u ku)

/-- On a noncollapsed table the full readings are exactly the blank rows.
    This needs no frame, transversal or shift. -/
theorem self_full (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (off : ¬ ∀ t, Contact.A Q e t)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full
    have all := (local_full_direction back).mp full
    rcases contact_reach sym loop run (frame_direction.mp (all e)) with z|⟨_,_,p,h⟩
    · exact z
    exact (off fun k => local_incidence (frame_direction.mpr
      ((p.1.2.2 h k).mpr (frame_direction.mp (all k))))).elim
  exact fun z => (local_full_direction back).mpr
    (fun k => .inr fun ⟨t,_,xt⟩ => z t xt)

/-- Testing the reference against its own direction suffices for every
    pair on every direction once full readings are identified. -/
theorem self_direction_iff
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (blank : ∀ x, CalFull (Contact.Agree Q) x → Origin Q x) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k x y, Contact.A Q k x → Contact.A Q k y →
      (Contact.Agree Q k x y ↔ Contact.Row Q x y) := by
  refine ⟨?_,fun all k x => ⟨fun r => ⟨.inl r,fun t _ => r t⟩,
    fun h => (all k x k h.1 (.inl (fun _ => Iff.rfl))).mp h.2⟩⟩
  intro point k x y kx ky
  refine ⟨?_,fun r t _ => r t⟩
  intro eq
  rcases (local_direction_classes back).mp ky with fy|fk|same
  · rcases (back k x).mp kx with fx|toX
    · exact fun t => ⟨fun h => (blank x fx t h).elim,fun h => (blank y fy t h).elim⟩
    have rev := (point x y).mpr ⟨(local_full_direction back).mp fy x,
      fun t xt => (toX _ _ eq t xt).symm⟩
    exact fun t => (rev t).symm
  · exact (Contact.whole Q x y).mpr (fk x y eq)
  have yx : Contact.A Q y x := (back y x).mpr
    (((back k x).mp kx).imp (fun h => h)
      (fun toX a b h => toX a b ((same a b).mpr h)))
  exact (point y x).mpr ⟨yx,(same _ _).mp eq⟩

#print axioms self_point_iff
#print axioms self_full
#print axioms self_direction_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
