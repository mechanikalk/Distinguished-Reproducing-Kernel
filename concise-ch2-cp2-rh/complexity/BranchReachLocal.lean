import BranchReachInhabited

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

/-- Even when the stage and cell vary from question to question,
    every positive answer requires a mark in one fixed part at the cut. -/
theorem branch_reach_local (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let localTo := fun d R b A (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, oneSource d R F → B F → finds b A F
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ B, throughStage d R h B →
          ∃ A, level q R A ∧ localTo d R b A B := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw gate siblings bothChildren twinSteps twinReading within localTo
  intro throughStage
  rintro t n d two power R r j q h b jq hb sum B ⟨i,hi,read⟩
  obtain ⟨a,ha,ai⟩ := branch_reach_distance w h i (rpow_count hb) hi
  have g := an_group w
  obtain ⟨l,ja⟩ := g.reversible.toProbeSum.total j a
  obtain ⟨m,li⟩ := g.reversible.toProbeSum.total l i
  have lbound := branch_add w (rpow_count jq) ha ja
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨z,_,az,_⟩ := rpow_total w ht ha
  obtain ⟨c,_,ic,_⟩ := rpow_total w ht hi.1
  obtain ⟨y,_,ly,_⟩ := rpow_total w ht lbound
  have lin := (ag_rows w am_refl am_refl (g.assoc ja ai li sum)).mp li
  rcases branch_reach_cell w ee back face sq miss turn t n d two power R r
    l y i c ly ic lin B read with no|⟨S,s,hit⟩
  · obtain ⟨T,tq⟩ := branch_reach_inhabited w ee t j q two jq R r
    exact ⟨T,tq,fun F f p => (no F f p).elim⟩
  obtain ⟨A,u,v⟩ := (branch_nested w ee t j a q z l y two jq az ja ly R S).mp s
  refine ⟨A,u,?_⟩
  intro F f p
  obtain ⟨U,atS,x⟩ := (hit F f).mp p
  exact ⟨U,(branch_nested w ee t a i z c h b two az ic ai hb A U).mpr ⟨S,v,atS⟩,x⟩

#print axioms branch_reach_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
