import BranchSourcePath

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

/-- At a split the stage must be the immediate
    predecessor of the remaining question count. Each continuation
    starts one stage earlier. -/
theorem branch_source_join (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    let reading := fun t d R i B =>
      ∃ j, Contact.A Q e j ∧ observes d R (atStage t i) e j B
    let downward := fun t d R h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
          P i Y → P i Z →
          (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let returnsFrom := fun t d R h L =>
      ∃ V, downward t d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ i j B (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop), rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
          returnsFrom t d R i (fun F T => B F → L F T) →
          returnsFrom t d R i (fun F T => ¬ B F → L F T) → returnsFrom t d R j L := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource agreeable atStage observes reading downward returnsFrom
  intro t n d two power R r
  rintro i j B L hi step ask ⟨Y,p,y⟩ ⟨Z,q,z⟩
  let V := fun F u v => (B F ∧ Y F u v) ∨ (¬ B F ∧ Z F u v)
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (B F) (B F) (Y F) (Z F) (Y F) (Z F)
  refine ⟨V,?_,?_⟩
  · intro P leaf split
    exact split i j B Y Z V hi step ask (p P leaf split) (q P leaf split)
      (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
  intro F f T eq
  obtain ⟨x,axis,obs⟩ := ask
  rcases ((branch_source_certain w ee t n d two power R r).2 B ⟨i,x,hi,axis,obs⟩).1 F f with yes|no
  · exact y F f T (fun u v => ((gate F).1 yes u v).symm.trans (eq u v)) yes
  exact z F f T (fun u v => ((gate F).2.1 no u v).symm.trans (eq u v)) no

#print axioms branch_source_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
