import BranchInquiryDescend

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

/-- One product entry distinguishes absence. Subsequent
    entries follow only the marked side. Every stable request
    with answers is met in at most the contact naming width. -/
theorem branch_inquiry_complete (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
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
    let soluble := fun d R (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ F, binary d R F → ∃ T, ∀ G, binary d R G → sameOn d R F G → agreeable L G T
    let productTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∃ W j, Contact.A Q e j ∧ takes d R (oneSource d R) W ∧
        takes d R (oneSource d R) (fun F => flip (W F)) ∧
        ∀ F, oneSource d R F → (diag (W F) e j ↔ B F) ∧ (diag (flip (W F)) e j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ j, IntrinsicSum Q n e j → ∀ L, soluble d R L →
          delivers (oneSource d R) (productTests d R) j L := by
  intro equal move stage level stable binary sameOn blank named localCells
  intro contact appears takes oneSource flip diag inquiries agreeable delivers soluble
  intro productTests
  intro t n d two power R r j step L ok
  obtain ⟨base,inputs,thin,_⟩ := branch_inquiry_range w ee back face sq miss turn t n d two power R r
  obtain ⟨marks,T,zero⟩ := branch_inquiry_labels Q e o ee d R _ base inputs thin L ok
  have whole := (branch_inquiry_level w ee d R).1
  have ask := branch_inquiry_filter w ee back face sq miss turn t n d two power R r _ whole
  refine branch_inquiry_join Q e o d R n j _ L (rpow_count power) step ask ?_ ?_
  · obtain ⟨Y,p,y⟩ := branch_inquiry_descend w ee back face sq miss turn t n d two power R r L marks
      n d power R r (fun _ u => u) whole
    refine ⟨Y,p,?_⟩
    rintro F f U eq ⟨A,a,_,yes⟩
    exact y F f U eq ⟨A,a,yes⟩
  refine ⟨fun _ => T,fun _ leaf _ => leaf n T (rpow_count power),?_⟩
  intro F f U eq no
  refine zero F f ?_ U eq
  rintro ⟨A,a,yes⟩
  exact no ⟨A,a,a,yes⟩

#print axioms branch_inquiry_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
