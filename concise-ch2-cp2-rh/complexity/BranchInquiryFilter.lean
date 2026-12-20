import BranchInquiryMeasured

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

/-- Keep the marks on a definite part of the level. Each
    entry of the restricted table still depends on a single parent.
    The two orders of its product with the transpose agree about
    the presence of a mark in that part. -/
theorem branch_inquiry_filter (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let productTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∃ W j, Contact.A Q e j ∧ takes d R (oneSource d R) W ∧
        takes d R (oneSource d R) (fun F => flip (W F)) ∧
        ∀ F, oneSource d R F → (diag (W F) e j ↔ B F) ∧ (diag (flip (W F)) e j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ H, binary d R H → productTests d R (fun F => ∃ A, level d R A ∧ H A ∧ F A) := by
  intro equal move stage level stable binary blank named localCells contact
  intro appears takes oneSource flip diag productTests
  intro t n d two power R r H ok
  obtain ⟨base,inputs,thin,_⟩ := branch_inquiry_range w ee back face sq miss turn t n d two power R r
  obtain ⟨_,j,_,axis,hit,_,diagLaw,law⟩ := branch_trace_sharp w ee back face sq miss turn t n d two power R r
  have take := ((law _ base inputs).2 (fun _ h => h)).1
  let keep := fun (F : (X → X → Prop) → Prop) A => H A ∧ F A
  have good (F : (X → X → Prop) → Prop) (f : oneSource d R F) : oneSource d R (keep F) := by
    have u := (branch_restrict Q e o d R H ok).1 F f.1
    exact ⟨u,(branch_sparse_native w ee back face sq miss turn t n d two power R r _ u).1.mp
      (fun A B a b x y => thin F f A B a b x.2 y.2)⟩
  let W := fun (F : (X → X → Prop) → Prop) (i j : X) => ∃ A, level d R A ∧ keep F A ∧ A i j
  have left : takes d R (oneSource d R) W := by
    refine ⟨?_,fun F f => take.2 _ (good F f)⟩
    intro F f i k
    obtain ⟨A,a,read⟩ := take.1 _ (good F f) i k
    exact ⟨A,a,fun G g eq => read _ (good G g)
      ⟨fun h => ⟨h.1,eq.mp h.2⟩,fun h => ⟨h.1,eq.mpr h.2⟩⟩⟩
  have right := branch_trace_flip w ee d R _ W left
  have both (F : (X → X → Prop) → Prop) (f : oneSource d R F) :
      (diag (W F) e j ↔ ∃ A, level d R A ∧ H A ∧ F A) ∧
      (diag (flip (W F)) e j ↔ ∃ A, level d R A ∧ H A ∧ F A) := by
    obtain ⟨a,b⟩ := diagLaw _ (good F f) e j
    exact ⟨a.trans ⟨fun z => z.1,fun z => ⟨z,hit⟩⟩,b.trans ⟨fun z => z.1,fun z => ⟨z,hit⟩⟩⟩
  refine ⟨?_,W,j,axis,left,right,both⟩
  intro F f
  rcases (branch_trace_definite w ee d R _ (fun G => diag (W G))
    (fun _ leaf _ join => join _ _ (leaf _ left) (leaf _ right)) F f).2 e j with yes|no
  · exact .inl ((both F f).1.mp yes)
  exact .inr (fun h => no ((both F f).1.mpr h))

#print axioms branch_inquiry_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
