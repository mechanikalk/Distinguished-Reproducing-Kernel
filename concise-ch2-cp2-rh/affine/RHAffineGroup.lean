import RHAffineCover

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


variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

/-- The order of the input rows may now be interchanged directly. -/
theorem affine_commute :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a b c, add a b c ↔ add b a c := by
  intro add a b c
  constructor
  · rintro ⟨o,zero,l⟩
    exact ⟨o,zero,affine_interchange bare live hit total l⟩
  rintro ⟨o,zero,l⟩
  exact ⟨o,zero,affine_interchange bare live hit total l⟩

/-- The sum with a fixed blank equals the difference test with
    the second argument moved to the other side. -/
theorem affine_balance (zero : Origin Q o) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ x y z, add x y z ↔ ActiveLink Q z y x o := by
  intro add x y z
  refine ⟨fun h => ?_,fun l => ⟨o,zero,active_rev (projection_flip l)⟩⟩
  exact active_rev (projection_flip
    (affine_exact bare live hit total (affine_origin bare live hit zero h)))

/-- Construct x+y by subtracting the opposite of x from y. -/
theorem affine_total (zero : Origin Q o) (a x : X) :
    ∃ y, ActiveLink Q o a x y := by
  obtain ⟨n,opp⟩ := affine_difference bare live hit total zero o a
  obtain ⟨y,sub⟩ := affine_difference bare live hit total zero x n
  exact ⟨y,active_join opp (active_rev (affine_interchange bare live hit total sub))⟩

/-- Both bracketings exist and give precisely the same graph,
    including for repeated names of one row. -/
theorem affine_associative (zero : Origin Q o) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a b c u, (∃ r, add a b r ∧ add r c u) ↔ (∃ s, add b c s ∧ add a s u) := by
  intro add a b c u
  have get (x y : X) : ∃ z, add x y z := by
    obtain ⟨z,l⟩ := affine_total bare live hit total zero x y
    exact ⟨z,o,zero,l⟩
  have rename {x y z v : X} (h : add x y z) (zv : Contact.Row Q z v) : add x y v := by
    obtain ⟨w,blank,l⟩ := h
    exact ⟨w,blank,active_join l (affine_exact bare live hit total
      (affine_rename bare live hit am_refl zv))⟩
  constructor
  · rintro ⟨r,ar,ru⟩
    obtain ⟨s,bs⟩ := get b c
    obtain ⟨v,av⟩ := get a s
    exact ⟨s,bs,rename av (am_rev (affine_associate bare live hit a b c r s u v ar ru bs av))⟩
  rintro ⟨s,bs,au⟩
  obtain ⟨r,ar⟩ := get a b
  obtain ⟨v,rv⟩ := get r c
  exact ⟨r,ar,rename rv (affine_associate bare live hit a b c r s v u ar rv bs au)⟩

/-- Both forward and reverse agreement hold at every direction. -/
theorem affine_direction :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  rintro add a x y u v k ⟨o,zero,l⟩ second
  have r := affine_exact bare live hit total (affine_origin bare live hit zero second)
  have edge := affine_interchange bare live hit total (active_join (active_rev l) r)
  exact pencil_agreement_all bare live (fun _ a _ _ => total a) k edge

/-- For a given difference, its silence is an exact test of agreement.
    This gives stability of agreement and then of individual entries. -/
theorem affine_agree (k : X) (nn : ¬ ¬ Contact.Agree Q k x y) : Contact.Agree Q k x y := by
  obtain ⟨i,j,ij⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  obtain ⟨_,l⟩ := affine_difference bare live ⟨i,j,ij⟩ total zero x y
  have quiet := (stable_difference bare live k zero l).mp nn
  exact (pencil_agreement_all bare live (fun _ a _ _ => total a) k l).mpr
    (fun t kt => ⟨fun h => (quiet t kt h).elim,fun ot => (zero t ot).elim⟩)

theorem affine_contact (nn : ¬ ¬ Q x y) : Q x y := by
  rcases total y with blank|⟨z,yz⟩
  · exact (nn (fun xy => blank x (bare_symmetric bare x y xy))).elim
  have zy := bare_symmetric bare y z yz
  have eq := affine_agree (x:=x) (y:=z) bare live hit total y
    (fun no => nn (fun xy => no (bare_meeting_reading bare xy zy)))
  exact (eq y (.inl am_refl)).mpr zy

#print axioms affine_commute
#print axioms affine_balance
#print axioms affine_total
#print axioms affine_associative
#print axioms affine_direction
#print axioms affine_agree
#print axioms affine_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
