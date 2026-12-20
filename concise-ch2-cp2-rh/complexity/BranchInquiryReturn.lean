import BranchInquiryFamilies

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

/-- At every recovered level one actual product supplies
    the row test. Even with fresh products at every question,
    the family threshold agrees with the one for individual
    parent questions on independently varying inputs. -/
theorem branch_inquiry_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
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
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
        (test : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
        (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        P n d R a m S V → test d R m S V (B n)
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let parentSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
    let inputSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let underBudget := fun (A C : X → X → X → Prop) =>
      ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
    let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
      P oneBudget → P (baseBudget size) →
      (∀ A C, P A → P C → P (combinedBudget A C)) →
      (∀ A C, P A → P C → P (productBudget A C)) →
      (∀ A C, P A → underBudget A C → P C) → P B
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
    let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
    let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
      ∀ A, level m S A → reports d R (fun F => V F A) k
    let answerable := fun d R m S V => canGive d R m S V allInputs
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let coversWidth := fun t R L =>
      ∃ B, generated L B ∧ ∀ n, rc_count Q e o n → ∃ d, inputSize t R n d ∧
        ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
    let primitiveSame := fun t L =>
      ∀ P, (∃ B, generated L B ∧ works t P (byDepth answerable) B) ↔
        ∃ A, generated L A ∧ works t P (byDepth checkedAt) A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    let bothOrders := fun d R C j =>
      takes d R C (raw d R) ∧ takes d R C (fun F => flip (raw d R F)) ∧
      productAt d R C (raw d R) (fun F => flip (raw d R F)) e j ∧
      productAt d R C (fun F => flip (raw d R F)) (raw d R) e j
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
    let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
      ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
        ¬ ro_less Q e o h k ∧ indexed k H ∧
        (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
        ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
    let cellTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ u v, (∀ F, B F ↔ W F u v) ∨ (∀ F, B F ↔ Y F u v)
    let rowTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ x, ∀ F, B F ↔ matchAt W Y i j F x
    let unitRow := fun x (T : X → X → Prop) => ∀ u v, T u v ↔ Q x v
    let returnRow := fun W Y i j F T => ∀ x, matchAt W Y i j F x → unitRow x T
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
    let exactRow := fun d R W Y i j F T => returnRow W Y i j F T ∧ (¬ finds d R F → blank T)
    let rowLaw := fun d R C W Y i j J p =>
      ∀ h, rc_count Q e o h →
        (delivers C J h (returnRow W Y i j) ↔ ¬ ro_less Q e o h p) ∧
        (delivers C J h (exactRow d R W Y i j) ↔ ¬ ro_less Q e o h d) ∧
        (delivers C J h (returnBit d R) ↔ ¬ ro_less Q e o h d)
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
    let tasks := fun t d R
        (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
    let verificationLaw := fun t d R C J p =>
      ∀ h, rc_count Q e o h →
        (tasks t d R (fun m S V => verification C J h m S V → construction C J h m S V) ↔
           SameRow Q h o ∨ ¬ ro_less Q e o h p) ∧
        (tasks t d R (fun m S V => verification C J h m S V → decision C J h m S V) ↔
           SameRow Q h o ∨ ¬ ro_less Q e o h d)
    let comparisonLaw := fun t d R C J =>
      ∀ h, rc_count Q e o h →
        (tasks t d R (fun m S V => construction C J h m S V → verification C J h m S V) ↔
          ¬ ro_less Q e o h d) ∧
        (tasks t d R (fun m S V => construction C J h m S V ↔ verification C J h m S V) ↔
          ¬ ro_less Q e o h d)
    let inquiryLaw := fun t d R C W Y i j J p =>
      readsParents d R C J ∧ (∀ h, rc_count Q e o h → ∀ L, delivers C J h L ↔ plan d R C h L) ∧
      rowLaw d R C W Y i j J p ∧ verificationLaw t d R C J p ∧ comparisonLaw t d R C J
    let allTests := fun d R B =>
      ∃ W Y i j, takes d R (oneSource d R) W ∧ takes d R (oneSource d R) Y ∧
        productAt d R (oneSource d R) W Y i j ∧ (rowTests W Y i j B ∨ cellTests W Y B)
    let contactCheck := fun d R m S V h => verification (oneSource d R) (allTests d R) h m S V
    let contactMake := fun d R m S V h => construction (oneSource d R) (allTests d R) h m S V
    let contactDecide := fun d R m S V h => decision (oneSource d R) (allTests d R) h m S V
    let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
    let passesTo := fun t L H K => ∀ P, atScale t L P H → atScale t L P K
    let contactSame := fun t L =>
      ∀ P, atScale t L P contactMake ↔ atScale t L P contactCheck
    ∃ t, IntrinsicSum Q e e t ∧
      (∀ n d, rpow_at Q e o t n d → ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ bothOrders d R (oneSource d R) j ∧
          inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j (allTests d R) p ∧
          inquiryLaw t d R (oneSource d R) (raw d R) (fun F => flip (raw d R F)) e j
            (rowTests (raw d R) (fun F => flip (raw d R F)) e j) p) ∧
      (∀ R, SameViews Q R → ∀ L,
        (contactSame t L ↔ coversWidth t R L) ∧
        (passesTo t L contactCheck contactMake ↔ coversWidth t R L) ∧
        (passesTo t L contactMake contactCheck ↔ coversWidth t R L) ∧
        (passesTo t L contactCheck contactDecide ↔ coversWidth t R L) ∧
        (contactSame t L ↔ primitiveSame t L)) ∧
      ∀ R, SameViews Q R → ¬ contactSame t (computed (parentSize t R)) ∧
        contactSame t (computed (inputSize t R)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro indexed fits reflects blank named direct localCells contact appears takes
  intro oneSource reads room oneBudget combinedBudget generated works injects lossless width
  intro parentSize inputSize baseBudget productBudget underBudget computed accepted canGive allInputs reports
  intro checkedAt answerable byDepth coversWidth primitiveSame raw flip productAt matchAt bothOrders
  intro readsParents inquiries agreeable delivers plan cellTests rowTests unitRow returnRow returnBit
  intro exactRow rowLaw markedBit candidate verification construction decision tasks verificationLaw comparisonLaw
  intro inquiryLaw allTests contactCheck contactMake contactDecide atScale passesTo contactSame
  obtain ⟨t,two,_,previous,_,_,sizes⟩ := branch_height_return w ee back face sq miss turn
  have comparison (R : X → X → Prop) (r : SameViews Q R) (L) :=
    ((branch_inquiry_families w ee back face sq miss turn t two L).2.2.2.trans
      (branch_height_cover w ee t two R r L).1).trans (previous R r L).1.symm
  refine ⟨t,two,?_,?_,?_⟩
  · intro n d power
    obtain ⟨p,hp,step⟩ := branch_inquiry_predecessor w t n d two power
    refine ⟨p,hp,step,?_⟩
    intro R r
    obtain ⟨base,inputs,thin,tests⟩ := branch_inquiry_range w ee back face sq miss turn t n d two power R r
    obtain ⟨_,j,_,axis,_,_,_,law⟩ := branch_trace_sharp w ee back face sq miss turn t n d two power R r
    have result := (law _ base inputs).2 (fun _ f => f)
    have prices := branch_inquiry_prices w ee back face sq miss turn t n d two power R r
      _ _ _ base inputs result.1 result.2.1 e j result.2.2.1 p hp step _ tests
    have rows := (branch_inquiry_joint w ee back face sq miss turn t n d two power R r
      _ _ _ base inputs result.1 result.2.1 e j result.2.2.1 p hp step).2.1
    exact ⟨j,axis,result,⟨tests,branch_inquiry_exact w ee d R _ _ base inputs thin tests,prices,
      branch_inquiry_forward w ee back face sq miss turn t n d two power R r _ _ base inputs thin tests p hp step,
      branch_inquiry_reverse w ee back face sq miss turn t n d two power R r _ _ base inputs thin tests p hp step⟩,rows⟩
  · intro R r L
    obtain ⟨forward,report,reverse,same⟩ := branch_inquiry_families w ee back face sq miss turn t two L
    have width := (branch_height_cover w ee t two R r L).1
    exact ⟨same.trans width,forward.trans width,reverse.trans width,report.trans width,comparison R r L⟩
  intro R r
  obtain ⟨low,high⟩ := sizes R r
  exact ⟨fun same => low ((comparison R r _).mp same),(comparison R r _).mpr high⟩

#print axioms branch_inquiry_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
