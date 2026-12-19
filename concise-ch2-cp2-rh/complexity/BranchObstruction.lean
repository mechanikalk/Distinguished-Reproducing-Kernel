import BranchDirectReturn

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

/-- Literal entry tests are answering tests, even at unspecified depth. -/
theorem branch_binary_entry (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R i j, binary d R (fun U => U i j) := by
  intro equal move stage level stable binary d R i j
  refine ⟨fun _ _ eq => eq i j,?_⟩
  intro U u
  have h := branch_last Q e o d R U u
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have test := branch_bottom w ee e am_refl U h i j
  rcases branch_occurs w ee e he U h i j with yes|no
  · exact .inl (test.mp yes)
  exact .inr (fun p => no (test.mpr p))

/-- Every terminal supplies a question obstructing erasure. One
    such question separates all terminals under common changes of
    context, with an actual distinguishing context for each pair. -/
theorem branch_visible_entry (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let factors := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R U, level m R U → ∃ j,
        U e j ∧ level m R (cross U) ∧ ¬ cross U e j ∧
        ¬ factors m R (fun V => V e j) ∧
        (∀ V W, level m R V → level m R W →
          (same m (fun A => A e j) V W ↔ equal V W)) ∧
        ∀ V W, level m R V → level m R W → ¬ equal V W →
          ∃ A, level m Q A ∧ ¬ (ReadThrough Q A V e j ↔ ReadThrough Q A W e j) := by
  intro equal move stage level stable same opposite cross paired factors t n d m two power dd R U u
  have hd := (branch_power_cancel w two power).1
  obtain ⟨s,z⟩ := (branch_project w d m hd dd R U).mp u
  obtain ⟨c,_,_,diff,rt⟩ := branch_crossing w ee back face sq miss U s
  have cu := (branch_root_level w d m hd dd R _ _ rt).mpr z
  obtain ⟨⟨j,hit⟩,only⟩ := branch_identify w ee s
  have no : ¬ cross U e j := fun p => diff ((only e j hit _ c).mp p)
  let F := fun V : X → X → Prop => V e j
  have f := branch_binary_entry w ee m R e j
  have law := branch_factor_test w ee back face sq miss d m hd dd R F f.1
  have block : ¬ factors m R F := fun h => no ((law.1.mp h U u).mp hit)
  obtain ⟨l,nl⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨y,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  have dy := ad_right w (an_group w) two am_one_left am_one_left prod
  have tm := am_move w prod am_refl am_refl ((an_group w).single dy dd)
  have pm := rpow_succ power nl tm
  have full := branch_faithful w ee face sq miss t l m two pm R F f.1 (fun h => block (law.2.1.mpr h))
  refine ⟨j,hit,cu,no,block,full,?_⟩
  intro V W v a neq
  exact (branch_distinguish w ee supply t l m two pm R F f V W v a).resolve_left
    (fun cmp => neq ((full V W v a).mp cmp))

#print axioms branch_binary_entry
#print axioms branch_visible_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
