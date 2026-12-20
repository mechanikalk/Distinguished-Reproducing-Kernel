import BranchTraceUnit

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

/-- One original unit works at all depths. On the same
    family compare a fixed positive cell, its internal row witness
    and an arbitrary decision from a single final cell. -/
theorem branch_trace_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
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
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    let matched := fun (C : ((X → X → Prop) → Prop) → Prop) W Y i j x =>
      ∃ F, C F ∧ matchAt W Y i j F x
    let indexedRows := fun d (H : X → Prop) =>
      ∃ I : X → X → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ x, I i x) ∧
        (∀ x, H x ↔ ∃ i, I i x) ∧
        ∀ i x, I i x → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j y, I j y → (SameRow Q i j ↔ SameRow Q x y)
    let recoverAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) W Y i j =>
      ∃ get : X → X → X → Prop, ∀ F, C F → ∀ x, matchAt W Y i j F x →
        ∀ y, SameRow Q x y → level d R (get y) ∧ F (get y)
    let oneProduct := fun d R C =>
      ∃ W Y i j, takes d R C W ∧ takes d R C Y ∧ productAt d R C W Y i j
    let bothOrders := fun d R C j =>
      takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
      productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
      productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
    let directCell := fun d R C =>
      ∃ W i j, takes d R C W ∧ ∀ F, C F → (W F i j ↔ finds d R F)
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (Z F i j ↔ finds d R F)
    let throughTree := fun d R C => ∃ Z i j, products d R C Z ∧ reportsAt d R C Z i j
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let walk := fun t n d R M Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
          P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B C V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          P i k S B V J → P i k T C W L →
          P j l A (fun F => ReadThrough Q (B F) (C F))
            (fun F => choose (query Q e e (B F)) (W F) (V F))
            (fun F U => level k S U ∨
              (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
        P n d R M Y H
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    let signalsEmpty := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (W F i j ↔ ¬ finds d R F)
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
    let decidesBy := fun d R C h =>
      ∃ k W i j, ¬ ro_less Q e o h k ∧ productLayers d R C k W ∧ readsExistence d R C W i j
    ∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
      bothOrders d Q (oneSource d Q) e ∧
      ∀ R, SameViews Q R →
        (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
        (∀ h, rc_count Q e o h → (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n)) ∧
        (∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
          ∀ C, (∀ F, C F → binary d R F) →
            productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
            (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e) ∧
        ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
          indexedRows d (matched (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j) ∧
          recoverAt d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j ∧
          (getMarked d R (oneSource d R) (fun F => diag (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
          ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (directCell d R C ↔ ¬ ro_less Q e o e d) ∧
            (oneProduct d R C ↔ ∀ F, C F → oneSource d R F) ∧
            (∀ h, rc_count Q e o h → (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
              (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F))) ∧
            ∀ W Y i k, takes d R C W → takes d R C Y → productAt d R C W Y i k →
              indexedRows d (matched C W Y i k) ∧ recoverAt d R C W Y i k := by
  intro equal move stage level stable binary sameOn finds query blank
  intro named root off point basic localCells contact appears takes oneSource
  intro raw getMarked flip diag productAt matchAt matched indexedRows recoverAt oneProduct
  intro bothOrders directCell products reportsAt throughTree marks choose walk productLayers signalsEmpty
  intro chooses readsExistence decidesBy
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,?_⟩
  intro n d power
  have unit := (branch_trace_unit w ee back face sq miss turn t n d two power Q (views_self Q)).2
    (branch_diagonal_product w ee).2.1
  refine ⟨unit,?_⟩
  intro R r
  obtain ⟨pos,full⟩ := branch_trace_full w ee back face sq miss turn t n d two power R r
  obtain ⟨_,j,_,axis,_,_,_,law⟩ := branch_trace_sharp w ee back face sq miss turn t n d two power R r
  have base := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.1
  have inputs : ∀ F, oneSource d R F → binary d R F := fun _ f => f.1
  have both := (law _ base inputs).2 (fun _ f => f)
  have loss := branch_trace_loss w ee t n d two power R r
  obtain ⟨number,use,last⟩ := loss _ _ _ base inputs both.1 both.2.1 e j both.2.2.1
  refine ⟨pos,full,branch_trace_dual w ee back face sq miss turn t n d two power R r,
    j,axis,both,number,use,last,?_⟩
  intro C basicC ok
  refine ⟨branch_trace_zero w ee t n d two power R r C basicC ok,(law C basicC ok).1,
    branch_trace_decision w ee back face sq miss turn t n d two power R r C basicC ok,?_⟩
  intro W Y i k u v test
  obtain ⟨count,recover,_⟩ := loss C W Y basicC ok u v i k test
  exact ⟨count,recover⟩

#print axioms branch_trace_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
