import BranchReachMark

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

/-- On contact records every cell of this stage is silent or
    reports exactly one part. The part is fixed before the input is given. -/
theorem branch_reach_cell (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, twinReading d R h B →
          (∀ F, oneSource d R F → ¬ B F) ∨
          ∃ S, level q R S ∧ ∀ F, oneSource d R F → (B F ↔ finds b S F) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw gate siblings bothChildren twinSteps twinReading
  let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
  let partMark := fun d R b F S => finds d R (portion b S F)
  rintro t n d two power R r j q h b jq hb sum B ⟨m,J,i,k,step,path,read⟩
  obtain ⟨x,y,cell⟩ := (branch_twin_cells w ee face sq miss turn i k).2
  have law (F : (X → X → Prop) → Prop) (f : oneSource d R F) :
      B F ↔ raw q R (partMark d R b F) x y :=
    (read F f).symm.trans ((cell _ _ (branch_twin_chain w ee face sq miss turn t two h J
      path _ _ (branch_twin_input w ee back face sq miss turn t n d two power R r m step F f))).trans
      (branch_reach_projection w ee back face sq miss turn t n d two power R r j q h b jq hb
        sum F f x y))
  rcases branch_pool_cell w ee q (branch_count w two jq).1 R r x y with no|⟨S,s,hit⟩
  · exact .inl (fun F f p => no _ ((law F f).mp p))
  refine .inr ⟨S,s,?_⟩
  intro F f
  have stablePart : stable (partMark d R b F) := by
    intro U V eq
    constructor
    · rintro ⟨A,a,u,p⟩
      exact ⟨A,a,(branch_reparent Q e o b U V eq A).mp u,p⟩
    rintro ⟨A,a,v,p⟩
    exact ⟨A,a,(branch_reparent Q e o b U V eq A).mpr v,p⟩
  have mark := (branch_reach_mark w ee back face sq miss turn t n d two power R r
    j q h b jq hb sum S s).2
  exact (law F f).trans ((hit _ stablePart).trans (mark F))

#print axioms branch_reach_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
