import BranchCutStep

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

/-- Every answering test has an exact depth of distinction under
    common returns. A detectable exchange keeps every branch visible.
    An undetected exchange permits descent to the previous depth. -/
theorem branch_cutoff (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
      IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
      (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
      (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
      (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
      ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
        (same d F U V ↔ equal A B)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, binary d R F → ∃ j k q h G, cut t n d R F j k q h G := by
  intro equal move stage level stable binary same cut t n d two power
  refine rpow_induct power (fun l m => ∀ R, SameViews Q R → ∀ F, binary m R F →
    ∃ j k q h G, cut t l m R F j k q h G) ?_ ?_
  · intro l m lo me R r F f
    have zero := (rpow_zero_iff w (an_sum_axis w am_unit am_unit two) lo).mpr me
    refine ⟨l,o,m,e,F,branch_full_cut w ee t l m two zero R F f ?_⟩
    intro U V u v
    have leaf := branch_leaf_row w ee m me R r
    exact ⟨fun _ i j => ((leaf U).mp u i j).symm.trans ((leaf V).mp v i j),
      branch_equal_test Q e o m F f.1 U V⟩
  intro i l a m prior ih il prod R r F f
  have aa := ad_right w (an_group w) two am_one_left am_one_left prod
  have ha := (branch_power_cancel w two prior).1
  rcases branch_exchange_test w ee face sq miss supply t i a m two prior aa R r F f with fixed|diff
  · obtain ⟨b,_,desc⟩ := branch_descent w ee back face sq miss supply a m ha aa R F f fixed
    obtain ⟨j,k,q,h,G,z⟩ := ih R r _ b
    have read := (branch_erasure w ee back face sq miss a m ha aa R F f.1).mp fixed
    obtain ⟨s,p,out⟩ := branch_raise_cut w t i l a m two il ha aa R F _ read desc j k q h G z
    exact ⟨j,s,q,p,G,out⟩
  obtain ⟨U,u,no⟩ := diff
  have later := rpow_succ prior il prod
  have full := branch_faithful w ee face sq miss t l m two later R F f.1 (fun yes => no (yes U u))
  exact ⟨l,o,m,e,F,branch_full_cut w ee t l m two later R F f full⟩

#print axioms branch_cutoff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
