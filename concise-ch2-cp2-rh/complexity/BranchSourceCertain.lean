import BranchSourceEntry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The fixed chain gives definite membership of
    every named source, even when it is blank or live elsewhere. -/
theorem branch_source_certain (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    let sourceTests := fun t d R B =>
      ∃ h j, rc_count Q e o h ∧ Contact.A Q e j ∧ observes d R (atStage t h) e j B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (∀ T, named T → level d R T ∨ ¬ level d R T) ∧
        ∀ B, sourceTests t d R B → respectsMarks d R B := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource atStage respectsMarks observes sourceTests
  intro t n d two power R r
  have maps := (branch_source_chain w ee t two).2
  constructor
  · intro T u
    obtain ⟨j,_,_,law⟩ := branch_source_axis w ee R r
    have read := law t n d power T
    rcases (maps n (rpow_count power)).1 T u with live|no
    · obtain ⟨x,row,_⟩ := branch_row live e
      rcases branch_cases w ee x j with yes|no
      · exact .inl (read.mp ((row j).mpr yes))
      exact .inr (fun p => no ((row j).mp (read.mpr p)))
    exact .inr (fun p => no e j (read.mpr p))
  rintro B ⟨h,j,hh,_,obs⟩
  exact branch_source_entry w ee d R _ e j B (maps h hh).1 obs

#print axioms branch_source_certain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
