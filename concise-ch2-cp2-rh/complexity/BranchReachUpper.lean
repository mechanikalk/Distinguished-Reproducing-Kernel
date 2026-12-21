import BranchReachScan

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

/-- A scan of all parts followed by the descent inside a marked
    part uses at most q plus h readings. The empty pattern has its own label. -/
theorem branch_reach_upper (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let labelsHere := fun d R L =>
      ∀ F, oneSource d R F → ∃ T, ∀ G, oneSource d R G → sameOn d R F G → agreeable L G T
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
    let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, IntrinsicSum Q h q i →
          ∀ L, labelsHere d R L → stageCost d R h i L := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource raw inquiries agreeable delivers labelsHere gate siblings bothChildren
  intro twinSteps twinReading within throughStage stageCost
  intro t n d two power R r j q h b jq hb sum i total L labels
  obtain ⟨marks,T,empty⟩ := branch_source_labels w ee back face sq miss turn t n d
    two power R r L labels
  have hh := rpow_count hb
  refine branch_reach_scan w ee back face sq miss turn t n d two power R r j q h b
    jq hb sum q h (branch_count w two jq).1 hh (level q R)
    (branch_index_level w ee t j q two jq R r) (fun _ a => a) i total L ?_ ?_
  · intro A a
    have inside (U : X → X → Prop) (u : level b A U) :=
      (branch_nested w ee t j h q b n d two jq hb sum power R U).mpr ⟨A,a,u⟩
    have down := branch_source_descend w ee face sq miss turn t n d two power R r L
      marks h b hb A (branch_last Q e o q R A a) inside
    obtain ⟨V,path,out⟩ := branch_twin_path w ee back face sq miss turn t n d two power
      R r h _ down
    refine ⟨V,?_,out⟩
    intro P leaf split
    refine path (fun k W => ¬ ro_less Q e o h k → P k W) ?_ ?_
      (fun lt => ro_strict w lt am_refl)
    · exact fun k T hk _ => leaf k T hk
    intro k l B Y Z W hk step ask left right route room
    have kh := (branch_inquiry_next w k l h hk step hh).mp room
    have bound : ¬ ro_less Q e o h k := fun lt => ro_reverse w kh lt
    exact split k l B Y Z W hk step ⟨k,⟨hk,bound⟩,ask⟩
      (left bound) (right bound) route
  refine ⟨fun _ => T,fun _ leaf _ => leaf h T hh,?_⟩
  intro F f U eq none
  refine empty F f ?_ U eq
  rintro ⟨A,a,hit⟩
  obtain ⟨S,s,u⟩ := (branch_nested w ee t j h q b n d two jq hb sum power R A).mp a
  exact none S s ⟨A,u,hit⟩

#print axioms branch_reach_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
