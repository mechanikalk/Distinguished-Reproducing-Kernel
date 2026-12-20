import BranchInquiryForward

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

/-- Constructing a passing candidate can be constant even
    when some other supplied check requires the whole width.
    Equality for all tasks holds exactly at the full width or above. -/
theorem branch_inquiry_reverse (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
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
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let tasks := fun t d R
        (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
    let comparisonLaw := fun t d R C J =>
      ∀ h, rc_count Q e o h →
        (tasks t d R (fun m S V => construction C J h m S V → verification C J h m S V) ↔
          ¬ ro_less Q e o h d) ∧
        (tasks t d R (fun m S V => construction C J h m S V ↔ verification C J h m S V) ↔
          ¬ ro_less Q e o h d)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C J, basic d R C → (∀ F, C F → binary d R F) →
      (∀ F, C F → sparse d R F) → readsParents d R C J →
        ∀ p, rc_count Q e o p → IntrinsicSum Q p e d → comparisonLaw t d R C J := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro off point sparse basic readsParents inquiries agreeable delivers markedBit candidate
  intro verification construction tasks comparisonLaw
  intro t n d two power R r C J base inputs thin tests p hp step h hh
  have full := branch_inquiry_universal w ee back face sq miss turn t n d two power R r
    C J base inputs thin tests h hh
  have need (all : tasks t d R (fun m S V =>
      construction C J h m S V → verification C J h m S V)) : ¬ ro_less Q e o h d := by
    obtain ⟨A,B,_,b,_,ok,make,sep⟩ := branch_inquiry_extra w ee back face sq miss turn t n d two power R r
    have count := rpow_one w (an_sum_axis w am_unit am_unit two)
    have check := all e t count Q (views_self Q) _ ok (make C J h hh) B b
    have bound := (branch_inquiry_exact w ee d R C J base inputs thin tests h hh _).mp check
    exact (branch_inquiry_lower w ee back face sq miss turn t n d p two power hp step R r
      C base h _ hh bound).1 sep
  refine ⟨⟨need,fun room a m count S s V ok _ => (full room a m count S s V ok).1⟩,?_,?_⟩
  · exact fun all => need (fun a m count S s V ok => (all a m count S s V ok).mp)
  intro room a m count S s V ok
  have both := full room a m count S s V ok
  exact ⟨fun _ => both.1,fun _ => both.2.1⟩

#print axioms branch_inquiry_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
