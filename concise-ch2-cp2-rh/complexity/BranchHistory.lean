import BranchIndexLevel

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

/-- Every history of binary readings can be recorded by an actual
    succession of roots over the unit. The two continuations can use
    different readings. No restriction on the questions is required
    beyond their giving answers on the inputs in question. -/
theorem branch_history (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level m Q (Y F)) ∧
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
    ∀ t, IntrinsicSum Q e e t → ∀ d R h W, asks d R h W →
      ∃ m, rpow_at Q e o t h m ∧ ∃ Y, traces d R m Y W := by
  intro equal move stage level stable binary asks traces t two d R h W tree
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨name,up,read⟩ := branch_report w ee face sq miss turn
  refine tree (fun j V => ∃ m, rpow_at Q e o t j m ∧ ∃ Y, traces d R m Y V) ?_ ?_
  · intro j T jo
    have power := rpow_null ht jo (show SameRow Q e e from am_refl)
    exact ⟨e,power,fun _ => Q,fun _ _ => branch_unit_return w e (branch_power_cancel w two power).1,
      fun _ _ _ _ _ _ _ => Iff.rfl⟩
  intro i j B Y Z V _ step bit left right answer
  obtain ⟨k,pk,L,al,rl⟩ := left
  obtain ⟨l,pl,N,an,rn⟩ := right
  have lk := rpow_congr w pl pk am_refl am_refl
  have hk := (branch_power_cancel w two pk).1
  obtain ⟨m,prod,_⟩ := am_total w ht k
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have pm := rpow_succ pk step prod
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  let prev := fun F => choose (B F) (L F) (N F)
  have atPrev (F : (X → X → Prop) → Prop) (b : binary d R F) : level k Q (prev F) := by
    have gate := branch_gate X (B F) (B F) (L F) (N F) Q Q
    rcases bit F b with yes|no
    · exact branch_change Q e o k Q _ _ (al F b) (fun x y => (gate.1 yes x y).symm)
    obtain ⟨v,x,ex,u,a,ea,pa⟩ := an F b
    have p : level k Q (N F) := ⟨v,x,ex,u,a,ea,rpow_move w pa am_refl lk am_refl⟩
    exact branch_change Q e o k Q _ _ p (fun x y => (gate.2.1 no x y).symm)
  let result := fun F => name (prev F) (B F)
  refine ⟨m,pm,result,?_,?_⟩
  · intro F b
    have p := atPrev F b
    exact (branch_root_level w k m hk kk Q _ _ (up _ (branch_last Q e o _ _ _ p) _ (bit F b))).mpr p
  intro F G u v eq
  have a := branch_last Q e o _ _ _ (atPrev F u)
  have b := branch_last Q e o _ _ _ (atPrev G v)
  obtain ⟨xy,pq⟩ := (read _ _ a b _ _ (bit F u) (bit G v)).mp eq
  have gf := branch_gate X (B F) (B F) (L F) (N F) Q Q
  have gg := branch_gate X (B G) (B G) (L G) (N G) Q Q
  rcases bit F u with pos|neg
  · have p := pq.mp pos
    have out := rl F G u v (fun x y => (gf.1 pos x y).symm.trans ((xy x y).trans (gg.1 p x y)))
    exact fun x y => ((answer F u).1 pos x y).trans ((out x y).trans ((answer G v).1 p x y).symm)
  have p := fun h => neg (pq.mpr h)
  have out := rn F G u v (fun x y => (gf.2.1 neg x y).symm.trans ((xy x y).trans (gg.2.1 p x y)))
  exact fun x y => ((answer F u).2 neg x y).trans ((out x y).trans ((answer G v).2 p x y).symm)

#print axioms branch_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
