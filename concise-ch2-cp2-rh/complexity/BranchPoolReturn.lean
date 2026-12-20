import BranchPoolFamilies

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

/-- Compare the same product operations on two
    presentations that determine each other cell by cell.
    Full independent inputs have a separate exact threshold. -/
theorem branch_pool_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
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
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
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
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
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
    let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
      ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
        rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
        ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    let parentCheck := fun d R m S V h => verification (oneSource d R) (poolTests d R) h m S V
    let parentMake := fun d R m S V h => construction (oneSource d R) (poolTests d R) h m S V
    let parentDecide := fun d R m S V h => decision (oneSource d R) (poolTests d R) h m S V
    let childCheck := fun d R m S V h => verification (oneSource d R) (childTests d R) h m S V
    let childMake := fun d R m S V h => construction (oneSource d R) (childTests d R) h m S V
    let childDecide := fun d R m S V h => decision (oneSource d R) (childTests d R) h m S V
    ∃ t, IntrinsicSum Q e e t ∧ ∀ R, SameViews Q R →
      (∀ n d, rpow_at Q e o t n d →
        (∀ h, rc_count Q e o h →
          (∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (delivers C (poolTests d R) h (returnBit d R) ↔ poolBound d R C h)) ∧
          (delivers (binary d R) (poolTests d R) h (returnBit d R) ↔ ¬ ro_less Q e o h d) ∧
          inputSize t R n d) ∧
        ∃ m j, IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ contactSize t R n j ∧
          (∀ F G, binary d R F → binary d R G →
            (equal (bothChildren m R F) (bothChildren m R G) ↔ equal (raw d R F) (raw d R G))) ∧
          (∀ i k, (∀ F, binary d R F → ¬ raw d R F i k) ∨
            ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (raw d R F i k ↔ bothChildren m R F e x)) ∧
          (∀ i k, (∀ F, binary d R F → ¬ bothChildren m R F i k) ∨
            ∃ x, Contact.A Q e x ∧ ∀ F, binary d R F → (bothChildren m R F i k ↔ raw d R F e x)) ∧
          (¬ ∃ W, poolTerm m R W ∧ ∀ F, oneSource d R F → equal (W (siblings F)) (raw d R F)) ∧
          (∀ B, childTests d R B →
            (∀ F, binary d R F → B F) ∨ (∀ F, binary d R F → ¬ B F) ∨
            ∃ A, level d R A ∧ ∀ F, binary d R F → (B F ↔ F A)) ∧
          tasks t d R (fun b S V =>
            parentCheck d R b S V j ∧ parentMake d R b S V j ∧ parentDecide d R b S V j)) ∧
      (∀ P, atScale t (computed (contactSize t R)) P parentCheck ∧
        atScale t (computed (contactSize t R)) P parentMake ∧
        atScale t (computed (contactSize t R)) P parentDecide) ∧
      ∃ P, atScale t (computed (contactSize t R)) P childCheck ∧
        ¬ atScale t (computed (contactSize t R)) P childMake ∧
        ¬ atScale t (computed (contactSize t R)) P childDecide := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro indexed fits reflects blank named off point sparse basic contact
  intro appears oneSource room oneBudget combinedBudget generated works injects lossless width
  intro inputSize baseBudget productBudget underBudget computed byDepth raw flip inquiries agreeable
  intro delivers returnBit markedBit candidate verification construction decision tasks atScale contactRecords
  intro contactSize poolTerm poolTests poolBound siblings bothChildren childTests parentCheck parentMake parentDecide
  intro childCheck childMake childDecide
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,?_⟩
  intro R r
  refine ⟨?_,branch_pool_families w ee back face sq miss turn t two R r⟩
  intro n d power
  have hd := (branch_count w two power).1
  obtain ⟨m,step⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨first,second⟩ := branch_pool_reindex w ee face sq miss turn d m hd step R r
  refine ⟨branch_pool_exact w ee back face sq miss turn t n d two power R r,m,j,step,next,
    (branch_inquiry_size w ee back face sq miss turn t n d j two power next R r j).mpr am_refl,
    ?_,first,second,branch_pool_obstruction w ee back face sq miss turn t n d two power R r m step,
    branch_pool_literal w ee face sq miss turn d hd R r,?_⟩
  · intro F G f g
    obtain ⟨left,right⟩ := branch_pool_preserve w ee face sq miss turn d m hd step R F G f g
    exact left.trans right.symm
  intro a b count S s V ok
  exact (branch_pool_tasks w ee back face sq miss turn t n d two power R r j next a b count S s V ok).1

#print axioms branch_pool_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
