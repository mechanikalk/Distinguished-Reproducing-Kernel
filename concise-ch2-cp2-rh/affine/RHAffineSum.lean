import RHAffineExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}


variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live



/-- Successive subtractions with live subtrahends commute as rows. -/
theorem affine_square (ai : Q a i) (bj : Q b j)
    (xa : ActiveLink Q x a y o) (xb : ActiveLink Q x b z o)
    (yb : ActiveLink Q y b u o) (za : ActiveLink Q z a v o) :
    Contact.Row Q u v := by
  apply stable_row bare
  intro no
  apply affine_shift bare live ai xa za
  intro xzyv
  apply affine_shift bare live bj xb yb
  intro xyzu
  apply affine_exchange bare live ⟨a,i,ai⟩ xzyv
  intro xyzv
  exact no (bare_projection_cancel bare (active_join (active_rev xyzu) xyzv))

/-- Moving a row by any live row preserves and reflects every
    directional comparison of absences, including at blank inputs. -/
theorem affine_read (kt : Q k t)
    (left : ActiveLink Q x k a o) (right : ActiveLink Q y k b o) (j : X) :
    (∀ t, Contact.A Q j t → (¬ Q x t ↔ ¬ Q y t)) ↔
    (∀ t, Contact.A Q j t → (¬ Q a t ↔ ¬ Q b t)) := by
  have hit : ∃ a b, Q a b := ⟨k,t,kt⟩
  apply (stable_direction bare live j hit).symm.trans
  apply Iff.trans _ (stable_direction bare live j hit)
  have nn := affine_shift bare live kt left right
  exact ⟨fun xy no => nn (fun h => (stable_transport bare live j h).mp xy no),
    fun ab no => nn (fun h => (stable_transport bare live j h).mpr ab no)⟩

/-- Replacing the chosen blank in the addition graph. -/
theorem affine_origin (hit : ∃ a b, Q a b) (zero : Origin Q o)
    (step : ∃ w, Origin Q w ∧ ActiveLink Q w a x y) : ¬ ¬ ActiveLink Q o a x y := by
  obtain ⟨w,blank,l⟩ := step
  have ow : Contact.Row Q o w :=
    fun t => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩
  exact fun no => affine_rename bare live hit (b:=a) ow am_refl (fun r => no (active_join r l))

/-- Every addition problem has an output under double negation.
    If the first input has a contact, subtract its opposite. -/
theorem affine_possible (hit : ∃ a b, Q a b) (zero : Origin Q o) (a x : X) :
    ¬ ¬ ∃ y, ActiveLink Q o a x y := by
  intro no
  have blank : Origin Q a := by
    intro t at'
    obtain ⟨n,opp,nz,_⟩ := projection_opposite bare zero at'
    apply nz
    intro i ni
    obtain ⟨y,sub⟩ := projection_difference bare zero ni x
    exact affine_exchange bare live hit sub (fun xy => no ⟨y,active_join opp (active_rev xy)⟩)
  have oa : Contact.Row Q o a :=
    fun t => ⟨fun ot => (zero t ot).elim,fun at' => (blank t at').elim⟩
  exact affine_diagonals bare live hit (c:=x) oa am_refl (fun h => no ⟨x,h⟩)

/-- Uniqueness and commutativity wherever both sums exist. -/
theorem affine_sum (hit : ∃ a b, Q a b) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a b c, add a b c →
      (∀ d, add a b d → Contact.Row Q c d) ∧
      (∀ d, add b a d → Contact.Row Q c d) ∧
      (∀ d, add a d c → Contact.Row Q b d) := by
  rintro add a b c ⟨o,zero,h⟩
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact stable_row bare (fun no => affine_origin bare live hit zero hd (fun l =>
      no (bare_projection_cancel bare (active_join (active_rev h) l))))
  · intro d hd
    exact stable_row bare (fun no => affine_origin bare live hit zero hd (fun l =>
      affine_exchange bare live hit l (fun r =>
        no (bare_projection_cancel bare (active_join (active_rev h) r)))))
  intro d hd
  exact stable_row bare (fun no => affine_origin bare live hit zero hd (fun l =>
    no (bare_projection_cancel bare (projection_flip (active_join (active_rev h) l)))))

/-- Parenthesization is immaterial wherever both evaluations exist. -/
theorem affine_associate (hit : ∃ a b, Q a b) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a b c r s u v, add a b r → add r c u → add b c s → add a s v → Contact.Row Q u v := by
  rintro add a b c r s u v ⟨o,zero,abr⟩ rcu bcs asv
  apply stable_row bare
  intro no
  apply affine_origin bare live hit zero rcu
  intro left
  apply affine_origin bare live hit zero bcs
  intro mid
  apply affine_origin bare live hit zero asv
  intro right
  apply affine_exchange bare live hit (active_join (active_rev abr) right)
  intro bsrv
  apply affine_exchange bare live hit mid
  intro ocbs
  apply affine_exchange bare live hit (active_join ocbs bsrv)
  intro orcv
  exact no (bare_projection_cancel bare (active_join (active_rev left) orcv))

#print axioms affine_square
#print axioms affine_read
#print axioms affine_origin
#print axioms affine_possible
#print axioms affine_sum
#print axioms affine_associate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
