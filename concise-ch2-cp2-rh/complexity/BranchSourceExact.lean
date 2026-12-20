import BranchSourceNeed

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

/-- Any output relation attainable by any collection
    of definite binary readings respecting the marks is attainable
    in the original chain, reading its stages in reverse order.
    A label for each pattern of marks is necessary and sufficient. -/
theorem branch_source_exact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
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
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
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
    let labelsHere := fun d R L =>
      ∀ F, oneSource d R F → ∃ T, ∀ G, oneSource d R G → sameOn d R F G → agreeable L G T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ j, IntrinsicSum Q n e j → ∀ L,
          (labelsHere d R L ↔ returnsFrom t d R j L) ∧
          (returnsFrom t d R j L ↔
            ∃ J h, (∀ B, J B → respectsMarks d R B) ∧ rc_count Q e o h ∧ delivers (oneSource d R) J h L) := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource inquiries agreeable delivers atStage respectsMarks observes reading downward
  intro returnsFrom labelsHere
  intro t n d two power R r j step L
  have tests := (branch_source_certain w ee t n d two power R r).2
  have ask := branch_source_path Q e o t d R j L
  have give := branch_source_supply w ee back face sq miss turn t n d two power R r j step L
  have need := branch_source_need w ee face sq miss turn t two d R
  have hj := rc_succ (rpow_count power) step
  refine ⟨⟨give,fun out => need _ tests j L hj (ask out)⟩,
    ⟨fun out => ⟨_,j,tests,hj,ask out⟩,?_⟩⟩
  rintro ⟨J,h,ok,hh,out⟩
  exact give (need J ok h L hh out)

#print axioms branch_source_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
