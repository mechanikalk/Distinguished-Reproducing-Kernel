import BranchTwinTasks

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

/-- The measured width itself supplies a common bound on all three
    descending routes for every family of legal requests. -/
theorem branch_twin_families (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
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
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let gate := fun i j => Q i j ∨ Links K i j
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let twinDown := fun d R h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → twinReading d R i B →
          P i Y → P i Z →
          (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let twinRoute := fun d R h L =>
      ∃ V, twinDown d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
    let twinCheck := fun d R m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) h =>
      ∀ T, level m S T → twinRoute d R h (markedBit (fun F => V F T))
    let twinMake := fun d R m S V h => twinRoute d R h (candidate m S V)
    let twinDecide := fun d R m S V h => twinRoute d R h (markedBit (fun F => finds m S (V F)))
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
      (∀ P, works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
        works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
        works t P (byDepth twinDecide) (baseBudget (contactSize t R))) ∧
      ∀ P, atScale t (computed (contactSize t R)) P twinCheck ∧
        atScale t (computed (contactSize t R)) P twinMake ∧
        atScale t (computed (contactSize t R)) P twinDecide := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource room oneBudget combinedBudget generated works
  intro injects width baseBudget productBudget underBudget computed byDepth raw agreeable markedBit
  intro candidate atScale contactRecords contactSize siblings bothChildren gate twinSteps twinReading twinDown
  intro twinRoute twinCheck twinMake twinDecide
  intro t two R r
  have common (n d : X) (power : rpow_at Q e o t n d) :
      ∃ j, rc_count Q e o j ∧ baseBudget (contactSize t R) n j j ∧
        ∀ U, SameViews Q U →
        ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d U m S V →
          twinCheck d U m S V j ∧ twinMake d U m S V j ∧ twinDecide d U m S V j := by
    obtain ⟨j,step⟩ := (an_group w).reversible.toProbeSum.total n e
    have size := (branch_inquiry_size w ee back face sq miss turn t n d j two power step R r j).mpr am_refl
    exact ⟨j,rc_succ (rpow_count power) step,⟨size,am_refl⟩,
      fun U u => branch_twin_tasks w ee back face sq miss turn t n d two power U u j step⟩
  have all : ∀ P, works t P (byDepth twinCheck) (baseBudget (contactSize t R)) ∧
      works t P (byDepth twinMake) (baseBudget (contactSize t R)) ∧
      works t P (byDepth twinDecide) (baseBudget (contactSize t R)) := by
    intro P
    refine ⟨?_,?_,?_⟩
    · intro n d power U u a m count S s V ok _
      obtain ⟨j,hj,c,good⟩ := common n d power
      exact ⟨j,j,hj,hj,c,(good U u a m count S s V ok).1⟩
    · intro n d power U u a m count S s V ok _
      obtain ⟨j,hj,c,good⟩ := common n d power
      exact ⟨j,j,hj,hj,c,(good U u a m count S s V ok).2.1⟩
    intro n d power U u a m count S s V ok _
    obtain ⟨j,hj,c,good⟩ := common n d power
    exact ⟨j,j,hj,hj,c,(good U u a m count S s V ok).2.2⟩
  have gen : generated (computed (contactSize t R)) (baseBudget (contactSize t R)) :=
    fun _ _ start _ => start _ (fun _ _ given _ _ _ => given)
  exact ⟨all,fun P =>
    ⟨⟨_,gen,(all P).1⟩,⟨_,gen,(all P).2.1⟩,⟨_,gen,(all P).2.2⟩⟩⟩

#print axioms branch_twin_families
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
