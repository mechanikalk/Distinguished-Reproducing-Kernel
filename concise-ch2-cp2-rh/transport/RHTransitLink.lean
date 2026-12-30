import RHTableClosure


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

/-- Two ordered pairs pass the same tests invariant under projection.
    Each projection uses (4) and (5) on the original table. Nothing is
    required to move, and no choice of an output is made. -/
def ProjectionLink (Q : X → X → Prop) (e x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

theorem transit_rev (h : ProjectionLink Q e x y u v) : ProjectionLink Q e u v x y :=
  fun B ok => (h B ok).symm

theorem transit_join (h : ProjectionLink Q e x y u v) (g : ProjectionLink Q e u v i j) :
    ProjectionLink Q e x y i j :=
  fun B ok => (h B ok).trans (g B ok)

theorem transit_edge (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ke : Q k e) (xy : Contact.Agree Q f x y) (ea : Contact.A Q e a)
    (eb : Contact.A Q e b) (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    ProjectionLink Q e x y a b :=
  fun _ ok => ok f i fi off k x y a b ke xy ea eb xa yb

/-- At a common first name, the unit test transports the original
    contact answer in both directions. -/
theorem transit_contact (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c)
    (h : ProjectionLink Q e a b a c) : Q e b ↔ Q e c :=
  ⟨fun b => (unit _ _ ea ec).mpr (transit_join ((unit _ _ ea eb).mp b) h),
   fun c => (unit _ _ ea eb).mpr (transit_join ((unit _ _ ea ec).mp c) (transit_rev h))⟩

/-- A paired comparison can be pulled back on the second side. -/
theorem transit_pull (sym : ∀ x y, Q x y → Q y x)
    (pair : Contact.Paired Q H G) (ux : G u x) (vy : G v y)
    (xy : Contact.Agree Q k x y) : Contact.Agree Q k u v := by
  intro i ki
  obtain ⟨j,ij⟩ := pair.1.1 i
  have kj := (pair.1.2.2 ij k).mp ki
  have flip (a b : X) : Q a b ↔ Q b a := ⟨sym a b,sym b a⟩
  exact (flip u i).trans ((pair.2.2 ij ux).trans ((flip j x).trans
    ((xy j kj).trans ((flip y j).trans ((pair.2.2 ij vy).symm.trans (flip i v))))))

#print axioms ProjectionLink
#print axioms transit_rev
#print axioms transit_join
#print axioms transit_edge
#print axioms transit_contact
#print axioms transit_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
