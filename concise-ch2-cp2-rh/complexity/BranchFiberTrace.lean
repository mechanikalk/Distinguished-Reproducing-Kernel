import BranchFiberSplit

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

/-- Record a complete flexible path on its own branches. Both the
    total allowance and the question allowance stay fixed even when
    new supplied tables can be formed between questions. -/
theorem branch_fiber_trace (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let records := fun (C : (((X → X → Prop) → Prop) → Prop)) b (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → level b Q (Y F)) ∧
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (W F) (W G)
    let trail := fun k h C L W b =>
      ∃ Y, flexible k h C L Y ∧ records C b Y W
    ∀ t, IntrinsicSum Q e e t → ∀ k h C L W, flexible k h C L W →
      ∀ b, rpow_at Q e o t h b → trail k h C L W b := by
  intro equal move stage level blank named enlarge mix probe routes fresh flexible records trail
  intro t two k h C L W run
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨name,up,tag⟩ := branch_report w ee face sq miss turn
  refine run (fun i a D S V => ∀ b, rpow_at Q e o t a b → trail i a D S V b) ?_ ?_ ?_ ?_
  · intro i a D S T hi ha b power
    refine ⟨fun _ => Q,?_,fun _ _ => branch_unit_return w b (branch_power_cancel w two power).1,
      fun _ _ _ _ _ _ _ => Iff.rfl⟩
    exact fun P stop _ _ _ => stop i a D S Q hi ha
  · intro i a D S V U fresh ih b power
    obtain ⟨Y,path,proof⟩ := ih b power
    exact ⟨Y,fun P stop add join ask => add i a D S V Y fresh (path P stop add join ask),proof⟩
  · intro i j a D S Y Z V U hi step y z law ih b power
    obtain ⟨A,path,proof⟩ := ih b power
    exact ⟨A,fun P stop add join ask =>
      join i j a D S Y Z V A hi step y z law (path P stop add join ask),proof⟩
  intro i j a l D S M B Y Z V hi step ha next u bit left right answer c power
  obtain ⟨b,_,prior,_⟩ := rpow_total w ht ha
  obtain ⟨m,prod,_⟩ := am_total w ht b
  have bb := ad_right w (an_group w) two am_one_left am_one_left prod
  have same := rpow_congr w (rpow_succ prior next prod) power am_refl am_refl
  obtain ⟨A,path,fit,read⟩ :=
    branch_fiber_split w ee name ⟨up,tag⟩ b m (branch_power_cancel w two prior).1 bb
      i j a l hi step ha next D S M B Y Z V u bit (left b prior) (right b prior) answer
  exact ⟨A,path,fun F f => (branch_level_move w m c same Q _).mp (fit F f),read⟩

#print axioms branch_fiber_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
