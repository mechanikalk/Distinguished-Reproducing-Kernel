import BranchSourceReflect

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

/-- Retaining all marks needs at least the measured
    width many questions. This lower bound allows every collection
    of definite binary tests respecting mark agreement. -/
theorem branch_source_lower (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ j, IntrinsicSum Q n e j → ∀ J, (∀ B, J B → respectsMarks d R B) →
          ∀ h, rc_count Q e o h → delivers (oneSource d R) J h (appears d R) →
            ¬ ro_less Q e o h j := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource inquiries agreeable delivers respectsMarks
  let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
  rintro t n d two power R r j step J tests h hh ⟨V,path,out⟩
  obtain ⟨b,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
  obtain ⟨code,fit,law⟩ := branch_source_capacity w ee face sq miss turn t two d R J tests h V path
    b size Q (views_self Q)
  obtain ⟨z,count,width⟩ :=
    (branch_inquiry_size w ee back face sq miss turn t n d j two power step R r j).mpr am_refl
  have record (U : X → X → Prop) (u : contactRecords z R U) : contactRecords d R U := by
    rcases u with a|no
    · exact .inl ((branch_level_move w z d (rpow_congr w count power am_refl am_refl) R U).mp a)
    exact .inr no
  obtain ⟨allowed,reflect⟩ := branch_source_reflect w ee d R
  let mark := fun (U A : X → X → Prop) => contact A U
  have ok (U : X → X → Prop) (u : contactRecords z R U) : oneSource d R (mark U) :=
    (branch_source_record w ee d R U (allowed U (record U u))).1
  refine (width.2 h b size).mp ⟨fun U => code (mark U),fun U u => fit _ (ok U u),?_⟩
  intro U T u a
  have both := law _ _ (ok U u) (ok T a)
  refine Iff.trans ?_ (reflect U T (record U u) (record T a))
  refine ⟨?_,both.1⟩
  intro tie A b
  have same := both.2 tie
  have first := out _ (ok U u) _ same
  have second := out _ (ok T a) _ (fun _ _ => Iff.rfl)
  exact (first.2 A b).trans (second.2 A b).symm

#print axioms branch_source_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
