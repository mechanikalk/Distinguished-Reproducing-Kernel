import BranchRepeatOutput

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

/-- With the same supplied table, a fixed unit-row cell reports
    the answer at the recovered depth. Any successful preparation
    requires at least this many two-sided returns. -/
theorem branch_repeat_sharp (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (J (W F) i j ↔ finds d R F)
    let atSomeDepth := fun d R C =>
      ∃ h J W i j, cycles h J ∧ takes d R C W ∧ passAt d R C W J i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ J, cycles n J → normalized d Q J → ∀ R, SameViews Q R →
        ∃ j, Contact.A Q e j ∧ R e j ∧
          ∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (atSomeDepth d R C ↔ ∀ F, C F → oneSource d R F) ∧
            ((∀ F, C F → oneSource d R F) →
              takes d R C (raw d R) ∧ passAt d R C (raw d R) J e j) ∧
            ∀ h G W i k, cycles h G → takes d R C W → passAt d R C W G i k →
              ¬ ro_less Q e o h n := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells contact appears takes oneSource raw tie cycles
  intro normalized passAt atSomeDepth
  intro t n d two power J path norm R r
  obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee R r
  refine ⟨j,axis,hit,?_⟩
  intro C base inputs
  have native := branch_sparse_native w ee back face sq miss turn t n d two power R r
  have build (all : ∀ F, C F → oneSource d R F) :
      takes d R C (raw d R) ∧ passAt d R C (raw d R) J e j := by
    refine ⟨(branch_repeat_raw w ee back face sq miss turn t n d two power R r C inputs
      (fun F f => (native F (inputs F f)).1.mpr (all F f).2)).1,?_⟩
    intro F f
    have eq := branch_repeat_output w ee back face sq miss turn t n d two power J norm R r F (all F f)
    exact (eq e j).trans ⟨fun x => x.1,fun x => ⟨x,hit⟩⟩
  have need := branch_repeat_necessary w ee t n d two power R r C
  refine ⟨⟨?_,fun all => ⟨n,J,raw d R,e,j,path,build all⟩⟩,build,?_⟩
  · rintro ⟨h,G,W,i,k,p,v,test⟩ F f
    have one := (need W base inputs v h G p i k test).1 F f
    exact ⟨inputs F f,(native F (inputs F f)).1.mp one⟩
  intro h G W i k p v test
  exact (need W base inputs v h G p i k test).2.1

#print axioms branch_repeat_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
