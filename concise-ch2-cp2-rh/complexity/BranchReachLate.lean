import BranchReachAvoid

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

/-- After fewer questions than parts there is one continuation shared by
    the blank record and every individual record in one whole part. -/
theorem branch_reach_late (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i V, inquiries (oneSource d R) (throughStage d R h) i V →
          ∀ p l, rc_count Q e o p → rc_count Q e o l → IntrinsicSum Q l p i → ro_less Q e o p q →
            ∃ A W, level q R A ∧ inquiries (oneSource d R) (throughStage d R h) l W ∧
              ∀ U, contactRecords b A U →
                equal (V (fun T => contact T U)) (W (fun T => contact T U)) := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource raw inquiries contactRecords gate siblings bothChildren twinSteps twinReading within
  intro throughStage
  intro t n d two power R r j q h b jq hb sum i V path p l hp hl plus low
  have tests := branch_reach_local w ee back face sq miss turn t n d two power R r j q h b jq hb sum
  obtain ⟨H,k,W,test,inside,hk,bound,idx,sub,quiet⟩ :=
    branch_reach_residual w ee d R q b _ tests i V path p l hp hl plus
  obtain ⟨A,a,out⟩ :=
    branch_reach_avoid w ee back face sq miss turn t j q two jq R r H test k p hk hp bound idx low
  refine ⟨A,W,a,sub,?_⟩
  intro U u
  have allowed := (branch_source_reflect w ee b A).1 U u
  refine quiet _ (branch_source_record w ee d R U allowed).1 ?_
  rintro S charged ⟨T,part,hit⟩
  rcases u with live|none
  · have eq := ((branch_source_record w ee b S U allowed).2 T part).mp hit
    have same := (branch_leaf w ee).2 b S A T U part live eq
    exact out ((test.1 S A same).mp charged)
  obtain ⟨x,y,_,yes⟩ := hit
  exact (none x y).mpr yes ee

#print axioms branch_reach_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
