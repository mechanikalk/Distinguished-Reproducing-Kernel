import BranchReachNeed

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

/-- Restoring the entire contact record must leave room for every
    member of an untouched part and the blank record after any shorter prefix. -/
theorem branch_reach_lower (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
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
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ i, rc_count Q e o i → stageCost d R h i (appears d R) →
          ∀ z, IntrinsicSum Q h q z → ¬ ro_less Q e o i z := by
  intro equal move stage level stable binary blank named contact appears
  intro oneSource raw inquiries agreeable delivers gate siblings bothChildren twinSteps twinReading
  intro within throughStage stageCost
  let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
  rintro t n d two power R r j q h b jq hb sum i hi ⟨V,path,out⟩ z hz lt
  have tests := branch_reach_certain w ee back face sq miss turn t n d two power R r h
  obtain ⟨s,ns⟩ := (an_group w).reversible.toProbeSum.total n e
  have ni := (branch_inquiry_next w n s i (rpow_count power) ns hi).mp
    (branch_source_lower w ee back face sq miss turn t n d two power R r s ns
      (throughStage d R h) tests i hi ⟨V,path,out⟩)
  have hh := rpow_count hb
  have room : ¬ ro_less Q e o i h := fun ih =>
    branch_lower w hh (rpow_count jq) (an_swap w sum) (ro_trans w ni ih)
  obtain ⟨p,hp,ph⟩ := branch_reach_distance w i h hi ⟨hh,room⟩
  have plus := an_swap w ph
  have low := (branch_prefix_order w h q p z i hh (branch_count w two jq).1 hp hz plus).mpr lt
  obtain ⟨A,W,a,sub,agree⟩ := branch_reach_late w ee back face sq miss turn
    t n d two power R r j q h b jq hb sum i V path p h hp hh plus low
  obtain ⟨code,fit,law⟩ := branch_source_capacity w ee face sq miss turn t two d R
    (throughStage d R h) tests h W sub b hb Q (views_self Q)
  obtain ⟨l,step⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨c,count,width⟩ := (branch_inquiry_size w ee back face sq miss turn
    t h b l two hb step A (branch_last Q e o q R A a) l).mpr am_refl
  have part (U : X → X → Prop) (u : contactRecords c A U) : contactRecords b A U := by
    rcases u with x|no
    · exact .inl ((branch_level_move w c b (rpow_congr w count hb am_refl am_refl) A U).mp x)
    exact .inr no
  have record (U : X → X → Prop) (u : contactRecords c A U) : contactRecords d R U := by
    rcases part U u with x|no
    · exact .inl ((branch_nested w ee t j h q b n d two jq hb sum power R U).mpr ⟨A,a,x⟩)
    exact .inr no
  obtain ⟨allowed,reflect⟩ := branch_source_reflect w ee d R
  let mark := fun (U T : X → X → Prop) => contact T U
  have ok (U : X → X → Prop) (u : contactRecords c A U) : oneSource d R (mark U) :=
    (branch_source_record w ee d R U (allowed U (record U u))).1
  refine (width.2 h b hb).mp ⟨fun U => code (mark U),fun U u => fit _ (ok U u),?_⟩
    (roc_next w step)
  intro U T u v
  have both := law _ _ (ok U u) (ok T v)
  refine Iff.trans ?_ (reflect U T (record U u) (record T v))
  refine ⟨?_,both.1⟩
  intro tie D x
  have same : equal (V (mark U)) (V (mark T)) := fun s l =>
    (agree U (part U u) s l).trans
      ((both.2 tie s l).trans (agree T (part T v) s l).symm)
  have first := out _ (ok U u) _ same
  have second := out _ (ok T v) _ (fun _ _ => Iff.rfl)
  exact (first.2 D x).trans (second.2 D x).symm

#print axioms branch_reach_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
