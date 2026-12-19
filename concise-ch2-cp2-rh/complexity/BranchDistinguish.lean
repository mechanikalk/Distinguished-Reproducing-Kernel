import BranchExchange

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

/-- Two answering tests either agree on every terminal or there is
    an actual terminal distinguishing them. -/
theorem branch_test_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → (F U ↔ G U)) ∨ ∃ U, level d R U ∧ ¬ (F U ↔ G U) := by
  intro equal move stage level stable binary t n d two power R r F G f g
  let Df := fun U => ¬ (F U ↔ G U)
  have transfer {A B : X → X → Prop} (eq : equal A B) (x : F A ↔ G A) : F B ↔ G B :=
    (f.1 A B eq).symm.trans (x.trans (g.1 A B eq))
  have respects : stable Df := fun A B eq =>
    ⟨fun no b => no (transfer (fun i j => (eq i j).symm) b),fun no a => no (transfer eq a)⟩
  have cases' (U : X → X → Prop) (u : level d R U) : (F U ↔ G U) ∨ Df U := by
    rcases f.2 U u with yes|no
    · rcases g.2 U u with pos|neg
      · exact .inl ⟨fun _ => pos,fun _ => yes⟩
      exact .inr (fun h => neg (h.mp yes))
    rcases g.2 U u with pos|neg
    · exact .inr (fun h => no (h.mpr pos))
    exact .inl ⟨fun a => (no a).elim,fun a => (neg a).elim⟩
  have test : binary d R Df :=
    ⟨respects,fun U u => (cases' U u).elim (fun h => .inr (fun no => no h)) (fun h => .inl h)⟩
  rcases branch_decision w ee supply t n d two power R r Df test with yes|no
  · exact .inr yes
  exact .inl (fun U u => (cases' U u).resolve_right (no U u))

/-- If the answers do not agree in all contexts, the distinguishing
    context is itself a terminal of the unit at the same depth. -/
theorem branch_distinguish (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R F, binary d R F → ∀ U V, level d R U → level d R V →
        same d F U V ∨ ∃ A, level d Q A ∧ ¬ (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V)) := by
  intro equal move stage level stable binary same t n d two power R F f U V u v
  have test (W : X → X → Prop) (z : level d R W) :
      binary d Q (fun A => F (ReadThrough Q A W)) := by
    refine ⟨fun A B eq => f.1 _ _ (branch_product_congr (Q:=Q) eq
      (show equal W W from fun _ _ => Iff.rfl)),?_⟩
    intro A a
    exact f.2 _ ((branch_terminal_product w ee d Q R A W a z R).mpr
      (fun _ _ => views_through z.1 (fun _ => Iff.rfl)))
  exact branch_test_pair w ee supply t n d two power Q (views_self Q) _ _ (test U u) (test V v)

/-- Check the effect of the actual compact exchange. Both of the
    compared tables remain in the same fiber. -/
theorem branch_exchange_test (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F, binary m R F →
        holds m R F (Links K) ∨
          ∃ U, level m R U ∧ ¬ (F U ↔ F (ReadThrough Q U (Links K))) := by
  intro equal move stage level stable binary holds t n d m two power dd R r F f
  have hd := (branch_power_cancel w two power).1
  obtain ⟨j,nj⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨l,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  have dl := ad_right w (an_group w) two am_one_left am_one_left prod
  have tm := am_move w prod am_refl am_refl ((an_group w).single dl dd)
  have test : binary m R (fun U => F (ReadThrough Q U (Links K))) := by
    refine ⟨fun A B eq => f.1 _ _ (branch_product_congr (Q:=Q) eq
      (show equal (Links K) (Links K) from fun _ _ => Iff.rfl)),?_⟩
    intro U u
    obtain ⟨h,z⟩ := (branch_project w d m hd dd R U).mp u
    have rt := (branch_exchange w ee face sq miss U h).1
    exact f.2 _ ((branch_root_level w d m hd dd R _ _ rt).mpr z)
  exact branch_test_pair w ee supply t j m two (rpow_succ power nj tm) R r F _ f test

#print axioms branch_test_pair
#print axioms branch_distinguish
#print axioms branch_exchange_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
