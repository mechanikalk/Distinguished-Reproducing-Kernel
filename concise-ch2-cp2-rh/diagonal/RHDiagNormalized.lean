import RHDiagScale
import RHDiagLeft
import RHDiagRight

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

/-- Every normalized perpendicular pair passes the entire
    comparison. Transpose the unit comparison to tie the two
    offsets together, then add one in the two opposite slots. -/
theorem diag_normalized (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (fj : Contact.A Q f j) (jj : Q j j) (ej : PathTurn Q f e e j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    PathTurn Q f e p q := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  have whole := diag_whole r zero ee fe probe
  obtain ⟨a,ea,pa,ap⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨b,fb,qb⟩ := echo_self sym norm zero ff (probe f q)
  have bq := diag_unit r zero ee fe de df fb qe qb
  have je := (incidence_match sym ee axis).mpr (ej.2 p q pf qe pq)
  have bj : Contact.Match Q b j e a := by
    have jq := (spin_agree sym (diag_reach sym norm jj)).mpr
      (show Contact.Agree Q j b q from fun i ji =>
        (qb i ((echo_line sym norm ff fj jj i).mpr ji)).symm)
    exact raw_chain (raw_transpose sym (raw_chain jq je))
      ((spin_agree sym (diag_reach sym norm ee)).mpr pa)
  refine ⟨pq,?_⟩
  intro t s tf se ts
  have js := (incidence_match sym ee axis).mpr (ej.2 t s tf se ts)
  have bs := diag_axial r ee ff comm fj jj ea fb bj js
  obtain ⟨w,read⟩ := ((raw_whole sym ee).mp whole).2 b s
  obtain ⟨z,wz⟩ := slide.toParallel.total w
  have left := diag_left r zero ee ff fe probe eq de df whole se bq wz read
  have ta := raw_of_match sym ee (echo_run sym norm ee fe) read.1
    (raw_chain (raw_flip bs) read.2.1)
  have right := diag_right r zero ee ff fe probe eq slide comm whole tf pf ea ap wz ta
  exact (incidence_match sym ee axis).mp (raw_chain left (raw_flip right))

#print axioms diag_normalized
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
