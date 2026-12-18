import RHLocalDirections
import RHNineClosure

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

open Nine

/-- In the nine-point model, the test pair (turn k, O) detects every
    direction through a nonzero k. This checks (4) at every reference. -/
theorem local_nine_direction (s : Bool) (k x : Pt) :
    Contact.A (Links (table s)) k x ↔ CalAxis (E s) k x := by
  refine (nine_directions s k x).trans ?_
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact .inr fun u v h => (nine_full.mpr rfl) u v h x
    · exact .inl (nine_full.mpr rfl)
    · exact .inr fun _ _ h => h
    rcases Decidable.em (scale .m k = O) with z|live
    · exact .inl (nine_full.mpr z)
    right
    intro u v agree
    have eq := read_dot agree
    have a (t : Pt) : dot (scale .m k) t = times .m (dot k t) :=
      (dot_comm _ t).trans ((dot_scale t .m k).trans (congrArg (times .m) (dot_comm t k)))
    exact (nine_read live).mpr ((a u).trans ((congrArg (times .m) eq).trans (a v).symm))
  rintro (full|incl)
  · exact .inr (.inl (nine_full.mp full))
  rcases Decidable.em (k=O) with z|live
  · exact .inl z
  have same : E s k (turn k) O :=
    (nine_read live).mpr ((perpendicular k).trans (dot_comm k O).symm)
  have det : dot x (turn k) = Nine.F.z := (read_dot (incl _ _ same)).trans (dot_comm x O)
  have test : ∀ p q : Pt, dot q (turn p) = Nine.F.z →
      p=O ∨ q=O ∨ p=q ∨ q=scale .m p := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact test k x det

/-- Both directional recovery and table recovery hold, and all unit
    names are fixed. The old geometric row condition still fails. -/
theorem local_nine_boundary (s : Bool) :
    (∀ k x, Contact.A (Links (table s)) k x ↔ CalAxis (E s) k x) ∧
    (∀ x, hs_unit (table s) x ↔ x = I) ∧
    (∀ x y z, RecoverFirst (table s) x y z ↔ table false x y z) ∧
    (∀ x y z, RecoverSecond (table s) x y z ↔ table true x y z) ∧
    ¬ Concise.ContactInput.rows (Links (table s)) :=
  ⟨local_nine_direction s,fun _ => nine_unit,(nine_exact s).1,(nine_exact s).2,nine_no_rows s⟩

#print axioms local_nine_direction
#print axioms local_nine_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
