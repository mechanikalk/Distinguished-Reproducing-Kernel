import BranchSeparation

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

/-- Test exactly the graph of the whole-row match on each selected
    face. Their centrality and period conditions single out precisely
    the square equation for the opposite unit. -/
theorem branch_turn_graph (w : rw_marked Q e o f M D P) (ee : Q e e)
    (sol : rax_solution Q e K L)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (en : IntrinsicSum Q e n o)
    (r : SameViews Q (Links K)) (unit : ∀ i, Links K e i ↔ Q n i)
    (s : SameViews Q T) :
    let H := fun x y => ∀ i, T x i ↔ Q y i
    let equation := ∀ i j, ReadThrough Q T T i j ↔ Links K i j
    (equation ↔ TableSelected K H) ∧ (equation ↔ TableSelected L H) := by
  intro H equation
  obtain ⟨a,ea,map⟩ := branch_scale w s
  have test := branch_root_scale w ee r unit s ea
  have graph : equation ↔ TableSelected K H := by
    refine Iff.trans ?_ (hs_selected_iff w k l en H).symm
    constructor
    · exact fun eq => ⟨a,test.mp eq,map⟩
    rintro ⟨c,cc,act⟩
    have ca := (act e a).mp ea
    have row := am_congr w (am_one_right w (ad_axis w cc)) ca am_refl am_refl
    exact test.mpr (am_move w cc row row am_refl)
  exact ⟨graph,graph.trans (hs_selected_both sol H)⟩

/-- The two actual contact faces witness both outcomes of the separation
    test. The failing side still admits a witness. Its reflection is the
    other witness and one ordered positive contact separates them. -/
theorem branch_turn (w : rw_marked Q e o f M D P) (ee : Q e e)
    (sol : rax_solution Q e K L)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (row : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let separates := fun R =>
      ∃ A : (X → X → Prop) → Prop,
        (∀ T U, (∀ i j, T i j ↔ U j i) → (A T ↔ A U)) ∧
        ∃ T, root R T ∧ A T ∧ ∀ U, root R U → A U → ∀ i j, T i j ↔ U i j
    fixed (Links L) ∧ hit (Links L) ∧ separates (Links L) ∧
    fixed (Links K) ∧ ¬ hit (Links K) ∧ ¬ separates (Links K) ∧
    (∃ T, root (Links K) T) ∧
    (∀ T, SameViews Q T →
      let H := fun x y => ∀ i, T x i ↔ Q y i
      (root (Links K) T ↔ TableSelected K H) ∧ (root (Links K) T ↔ TableSelected L H)) ∧
    ∀ T, root (Links K) T →
      root (Links K) (fun i j => T j i) ∧ (∃ i, T e i ∧ ¬ T i e) ∧
      ∀ U, root (Links K) U → (∀ i j, T i j ↔ U i j) ∨ (∀ i j, T j i ↔ U i j) := by
  intro root fixed hit separates
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have r := branch_compact w row
  have unit := (row e n).mp en
  have s := views_congr (views_self Q) back
  have fl : fixed (Links L) :=
    fun i j => (back i j).symm.trans (Iff.trans ⟨w.1 _ _,w.1 _ _⟩ (back j i))
  have hl : hit (Links L) := ⟨e,(back e e).mp ee⟩
  have fk := (branch_symmetric w ee r unit).mpr (an_self w en)
  have no : ¬ hit (Links K) := fun h =>
    am_one_live w (ro_proper w (ro_unit w).1 ((branch_hit w ee r unit).mp h) en).1
  have sep := branch_separation w ee (Links K) r fk
  refine ⟨fl,hl,(branch_separation w ee _ s fl).1.mpr hl,fk,no,fun h => no (sep.1.mp h),
    ?_,?_,?_⟩
  · obtain ⟨x,axis,_,_,test⟩ := branch_lift w ee r
    obtain ⟨T,h⟩ := supply x axis
    exact ⟨T,(test T).mp h⟩
  · intro T t H
    obtain ⟨tc,tl⟩ := branch_turn_graph w ee sol k l en r unit t
    exact ⟨⟨fun h => tc.mp h.2,fun h => ⟨t,tc.mpr h⟩⟩,
      ⟨fun h => tl.mp h.2,fun h => ⟨t,tl.mpr h⟩⟩⟩
  intro T h
  obtain ⟨tr,test⟩ := sep.2 T h
  obtain ⟨a,ea,_⟩ := branch_scale w h.1
  have aa := (branch_root_scale w ee r unit h.1 ea).mp h.2
  refine ⟨tr,?_,?_⟩
  · obtain ⟨i,ei⟩ := (branch_identify w ee h.1).1
    exact ⟨i,ei,fun ie => no (test.mp (((branch_identify w ee h.1).2 e i ei _ tr.1).mp ie))⟩
  intro U u
  obtain ⟨b,eb,_⟩ := branch_scale w u.1
  have bb := (branch_root_scale w ee r unit u.1 eb).mp u.2
  rcases rr_square_split w aa bb with same|neg
  · exact .inl ((branch_same_scale w h.1 u.1 ea eb).mpr same)
  obtain ⟨c,_,ac,_⟩ := am_star_total w (ad_axis w aa)
  have ec := (branch_transpose w h.1 ea ac).2
  exact .inr ((branch_same_scale w tr.1 u.1 ec eb).mpr (an_unique w (an_skew w en aa ac) neg))

#print axioms branch_turn_graph
#print axioms branch_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
