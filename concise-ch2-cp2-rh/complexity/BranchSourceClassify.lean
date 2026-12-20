import BranchSourceOutside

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

/-- Every well-defined cell after a fixed sequence
    either vanishes or asks for a whole part of the original level.
    The same entry can be read at the same stage of the unit chain. -/
theorem branch_source_classify (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ h b, rpow_at Q e o t h b → ∀ J, cycles h J → ∀ i j B,
        observes d R J i j B →
          (∀ F, oneSource d R F → ¬ B F) ∨
          ∃ S, SameViews Q S ∧ (∀ A, level b S A → level d R A) ∧
            ¬ ro_less Q e o n h ∧
            (∀ F, oneSource d R F → (B F ↔ ∃ A, level d R A ∧ level b S A ∧ F A)) ∧
            ∃ z, Contact.A Q e z ∧ observes d R (atStage t h) e z B := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource tie cycles atStage observes
  intro t n d two power R r h b size J route i j B obs
  rcases branch_source_probe w ee t h b two size J route i j with no|⟨S,s,law⟩
  · refine .inl ?_
    rintro F ⟨_,T,u⟩ yes
    exact no T u.1 ((obs F T u).mpr yes)
  obtain ⟨_,norm⟩ := (branch_repeat_normal w ee t two h J route).2 b size
  have inside (A : X → X → Prop) (a : level b S A) : level d R A := by
    have namedA : SameViews Q A ∨ (∀ u v, ¬ A u v) := .inl (branch_last Q e o b S A a)
    exact branch_source_outside w ee t n d two power R r J i j B norm.2.1 obs A namedA
      ((law A namedA).mpr a)
  have full := branch_size_mono w b d (branch_count w two size).1 (branch_count w two power).1
    _ _ (branch_index_level w ee t h b two size S s) (branch_index_level w ee t n d two power R r) inside
  obtain ⟨z,axis,_,atZ⟩ := branch_source_axis w ee S s
  refine .inr ⟨S,s,inside,fun lt => full ((branch_depth_order w t n d h b two power size).mp lt),?_,
    z,axis,?_⟩
  · rintro F ⟨_,T,u⟩
    exact (obs F T u).symm.trans (((law T u.1)).trans (branch_source_part w ee d R b S inside F T u))
  intro F T u
  exact (atZ t h b size T).trans ((law T u.1).symm.trans (obs F T u))

#print axioms branch_source_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
