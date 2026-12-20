import BranchInquiryBit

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

/-- Returning the middle row on success saves exactly
    the last split. Reporting failure as well costs the whole
    width, even when only a verdict is required. -/
theorem branch_inquiry_prices (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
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
    let unitRow := fun x (T : X → X → Prop) => ∀ u v, T u v ↔ Q x v
    let returnRow := fun W Y i j F T => ∀ x, matchAt W Y i j F x → unitRow x T
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
    let exactRow := fun d R W Y i j F T => returnRow W Y i j F T ∧ (¬ finds d R F → blank T)
    let rowLaw := fun d R C W Y i j J p =>
      ∀ h, rc_count Q e o h →
        (delivers C J h (returnRow W Y i j) ↔ ¬ ro_less Q e o h p) ∧
        (delivers C J h (exactRow d R W Y i j) ↔ ¬ ro_less Q e o h d) ∧
        (delivers C J h (returnBit d R) ↔ ¬ ro_less Q e o h d)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
        takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
          ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
          ∀ J, readsParents d R C J → rowLaw d R C W Y i j J p := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt readsParents inquiries agreeable delivers
  intro unitRow returnRow returnBit exactRow rowLaw
  intro t n d two power R r C W Y base inputs left right i j verdict p hp step J tests h hh
  have thin := branch_trace_sparse w ee d R C W Y base inputs left right i j verdict
  have exactTest := branch_inquiry_exact w ee d R C J base inputs thin tests h hh
  have lower := branch_inquiry_lower w ee back face sq miss turn t n d p two power hp step R r C base h
  have full := branch_inquiry_full w ee t n d two power R r C h
  obtain ⟨labels,empty,sees,apart⟩ :=
    branch_inquiry_middle w ee d R C W Y base inputs left right i j verdict
  obtain ⟨hits,missesAll,distinguish⟩ := branch_inquiry_bit Q e o ee d R C
  refine ⟨(exactTest _).trans ⟨fun havePlan => (lower _ hh havePlan).2 apart,?_⟩,
    (exactTest _).trans ⟨fun havePlan => (lower _ hh havePlan).1 sees,full _ labels empty⟩,
    (exactTest _).trans ⟨fun havePlan => (lower _ hh havePlan).1 distinguish,full _ hits missesAll⟩⟩
  intro room
  have names : ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable (returnRow W Y i j) F T := by
    intro A a
    obtain ⟨T,label⟩ := labels A a
    exact ⟨T,fun F f x U eq => (label F f x U eq).1⟩
  obtain ⟨A,a⟩ := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.2.2.2
  obtain ⟨T,label⟩ := names A a
  refine branch_inquiry_omit w ee t n d p two power step R C inputs h _ names room A T a label ?_
  intro F f no U _ x m
  exact (no ((verdict F f).mp ⟨x,m⟩)).elim

#print axioms branch_inquiry_prices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
