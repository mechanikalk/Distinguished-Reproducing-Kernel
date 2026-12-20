import BranchPoolMinimum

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

/-- One relation, independent of level and input,
    returns the members separately. It has a sharp repetition
    count on all markings and a sharp symmetry test on one
    reverse step. Its observation goes beyond product cells. -/
theorem branch_pool_extension (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let point := fun A => fun V => equal A V
    let square := fun A => ReadThrough Q A A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
    let invariantMarks := fun m R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level m R U → (F U ↔ F (ReadThrough Q U A))
    let memberSteps := fun (H : (X → X → Prop) → X → X → Prop) n J =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun T => T)) →
        (∀ i j K, rc_count Q e o i → IntrinsicSum Q i e j → P i K → P j (fun T => K (H T))) →
        P n J
    ∃ H, respectsPools H ∧
      (∀ G, respectsPools G → ∀ F, (∀ U, F U → SameViews Q U) →
        ∀ T, equal T (mergedTables F) → equal (G T) (H T)) ∧
      (∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
        ∃ J, memberSteps H n J ∧ ∀ R, SameViews Q R →
          (∀ F T, equal T (raw d R F) → ∀ i j, J T i j ↔ finds d R F ∧ R i j) ∧
          (∃ j, Contact.A Q e j ∧ ∀ F, J (raw d R F) e j ↔ finds d R F) ∧
          ∀ G, respectsPools G → ∀ h V, memberSteps G h V →
            ∀ i j, (∀ A, level d R A → V (raw d R (point A)) i j) → ¬ ro_less Q e o h n) ∧
      ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
        (∀ F, stable F → equal (H (bothChildren m R F)) (raw d R F)) ∧
        (∀ F, binary m R F →
          (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K))) ∧
        ∀ A, level d R A →
          (∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
            ∀ F, stable F →
              (H (raw m R F) e i ↔ lowerMarks F A) ∧
              (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k)) ∧
          ¬ poolTests m R (fun F => lowerMarks F A) := by
  intro equal move stage level stable binary finds blank named root
  intro point square raw flip poolTerm poolTests siblings bothChildren mergedTables respectsPools
  intro lowerMarks invariantMarks memberSteps
  obtain ⟨_,_,rule,unique⟩ := branch_pool_union w ee
  refine ⟨_,rule,unique,?_,?_⟩
  · intro t n d two power
    obtain ⟨J,path,law⟩ := branch_pool_iterate w ee t n d two power _ rule
    refine ⟨J,path,?_⟩
    intro R r
    obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee R r
    refine ⟨law R r,⟨j,axis,?_⟩,branch_pool_minimum w ee t n d two power R r⟩
    intro F
    exact (law R r F _ (fun _ _ => Iff.rfl) e j).trans ⟨fun p => p.1,fun p => ⟨p,hit⟩⟩
  intro d m hd step R
  exact ⟨branch_pool_undo w ee face sq miss turn _ rule d m hd step R,
    fun F f => (branch_pool_symmetry w ee back face sq miss turn _ rule d m hd step R F f).2,
    fun A a => ⟨branch_pool_entry w ee face sq miss turn _ rule d m hd step R A a,
      branch_pool_two w ee face sq miss turn d m hd step R A a⟩⟩

#print axioms branch_pool_extension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
