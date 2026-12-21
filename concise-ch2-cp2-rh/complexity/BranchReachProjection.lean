import BranchReachDistance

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

/-- At a cut of the return tree, the parent ancestor is exactly the
    union of the marked parts at that cut. This includes the empty record. -/
theorem branch_reach_projection (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
    let partMark := fun d R b F S => finds d R (portion b S F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ F, oneSource d R F →
          equal (atStage t h (raw d R F)) (raw q R (partMark d R b F)) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw atStage portion partMark
  intro t n d two power R r j q h b jq hb sum F f
  have nest := branch_nested w ee t j h q b n d two jq hb sum power R
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F f.1
  have thin := law.1.mpr f.2
  intro x y
  constructor
  · rintro ⟨m,S,size,member,hit⟩
    have atS := (branch_level_move w m b (rpow_congr w size hb am_refl am_refl)
      S (raw d R F)).mp member
    obtain ⟨_,A,a,p,_⟩ := (branch_identify w ee (branch_last Q e o b S _ atS)).1
    have sa := branch_change Q e o b S _ A atS (law.2.2.2 A a p thin)
    obtain ⟨T,tq,ta⟩ := (nest A).mp a
    have ts := (branch_leaf w ee).2 b T S A A ta sa (fun _ _ => Iff.rfl)
    exact ⟨S,branch_change Q e o q R T S tq ts,⟨A,a,sa,p⟩,hit⟩
  rintro ⟨S,_,⟨A,a,sa,p⟩,hit⟩
  have eq := law.2.2.2 A a p thin
  exact ⟨b,S,hb,branch_change Q e o b S A _ sa (fun i k => (eq i k).symm),hit⟩

#print axioms branch_reach_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
