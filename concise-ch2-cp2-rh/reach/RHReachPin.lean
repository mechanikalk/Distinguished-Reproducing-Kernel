import RHReachReading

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


/-- If a direction has only one live row, so does each direction
    having a contact with it. -/
theorem reach_thin (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) (ab : Q a b) :
    ∀ c l, Contact.A Q b c → Q c l → Contact.Row Q c b := by
  intro c l bc cl
  obtain ⟨u,au,cu⟩ := reg _ _ _ _ (sym _ _ ab) cl bc
  have ua := thin _ _ au (sym _ _ cu)
  have ca := (rw_column sym ua).mp cu
  exact am_rev (ge_touch (frame_direction.mp bc) (sym _ _ ab) ca)

/-- One live point missing its diagonal excludes any such direction.
    A putative singleton would propagate across a common hit. If
    there were no hit the two directions would already coincide. -/
theorem reach_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := target _ _ xj
  have nope (only : ∀ b l, Contact.A Q x b → Q b l → Contact.Row Q b x) : False :=
    no ((only v x xv (sym _ _ hit) x).mp (sym _ _ hit))
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))

/-- A live row containing all contacts of a self-contacting mark
    must agree with the mark on the whole table. -/
theorem reach_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply reach_rich (a:=x) sym reg target bad
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim

theorem reach_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (rule : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (reach_quiet sym flat reg ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (rule e a o a u v ee ao au).mpr av
  have go {p q j : X} (ep : Contact.A Q e p) (eq' : Contact.A Q e q)
      (same : Contact.Agree Q e p q) (pj : Q p j) : Contact.Row Q p q := by
    obtain ⟨i,pi',hit⟩ := target _ _ pj
    have line := flat _ _ _ _ ee pj ep
    exact ge_touch (frame_direction.mp ((line q).mp eq')) hit ((same i ((line i).mpr pi')).mp hit)
  have same : Contact.Agree Q e u v := fun t et => (xu t et).symm.trans (xv t et)
  exact fun j => ⟨fun uj => (go eu ev same uj j).mp uj,
    fun vj => (go ev eu (fun t et => (same t et).symm) vj j).mp vj⟩

#print axioms reach_thin
#print axioms reach_rich
#print axioms reach_pin
#print axioms reach_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
