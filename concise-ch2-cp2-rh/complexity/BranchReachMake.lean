import BranchReachPick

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

/-- The identity task can omit one part from the scan. A descent
    in that part also gives a valid answer when every mark is absent. -/
theorem branch_reach_make (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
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
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let identityTask := fun (F : (X → X → Prop) → Prop) => F
    let gate := fun i j => Q i j ∨ Links K i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
          stagedMake h d R d R identityTask i := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw inquiries agreeable delivers candidate construction identityTask gate
  intro siblings bothChildren twinSteps twinReading within throughStage stagedMake
  intro t n d two power R r j q h b jq hb sum p i _ step total
  obtain ⟨A,a⟩ := branch_reach_inhabited w ee t j q two jq R r
  obtain ⟨k,hk,kq,rest⟩ := branch_omit w ee t j q two jq R A a
  have pk := rc_injective w step kq am_refl
  have count := (ag_rows w am_refl pk am_refl).mp total
  have pick (S : X → X → Prop) (s : level q R S) :=
    branch_reach_pick w ee back face sq miss turn t n d two power R r h b hb S
      (branch_last Q e o q R S s) (fun U u =>
        (branch_nested w ee t j h q b n d two jq hb sum power R U).mpr ⟨S,s,u⟩)
  refine branch_reach_scan w ee back face sq miss turn t n d two power R r
    j q h b jq hb sum k h hk (rpow_count hb) (fun S => level q R S ∧ ¬ equal A S)
    rest (fun _ s => s.1) i count (candidate d R identityTask) ?_ ?_
  · intro S s
    obtain ⟨V,path,ok⟩ := pick S s.1
    refine ⟨V,path,?_⟩
    intro F f U eq hit
    have out := ok F f U eq
    exact ⟨out.1,fun _ => out.2 hit⟩
  obtain ⟨V,path,ok⟩ := pick A a
  refine ⟨V,path,?_⟩
  intro F f U eq quiet
  have out := ok F f U eq
  refine ⟨out.1,?_⟩
  rintro ⟨B,atB,hit⟩
  obtain ⟨S,s,u⟩ := (branch_nested w ee t j h q b n d two jq hb sum power R B).mp atB
  rcases (branch_table_test w ee q R A a).2 S s with same|diff
  · exact out.2 ⟨B,(branch_reparent Q e o b A S same B).mpr u,hit⟩
  exact (quiet S ⟨s,diff⟩ ⟨B,u,hit⟩).elim

#print axioms branch_reach_make
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
