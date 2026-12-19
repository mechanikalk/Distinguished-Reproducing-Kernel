import BranchBoundAdd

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

/-- Combine the actual two subtrees with the row product. A missing
    unit contact traces back to a passing parent. A single passing
    parent contributes exactly one doubling on either side. -/
theorem branch_live_join (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ t d m, IntrinsicSum Q e e t → rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
        ∀ Y Z, built d S Y → codes t d S Y → built d T Z → codes t d T Z →
          built m R (fun F => ReadThrough Q (Y F) (Z F)) ∧
          codes t m R (fun F => ReadThrough Q (Y F) (Z F)) := by
  intro equal move stage level stable binary finds within marks codes choose built root
  intro t d m two hd dd R S T r s z diff Y Z left ly right rz
  have first := branch_front w ee hd dd R r
  have sub (A : X → X → Prop) (a : root R A) (U : X → X → Prop) (u : level d A U) :=
    (first U).mpr ⟨A,a,u⟩
  have split (U : X → X → Prop) (u : level m R U) : level d S U ∨ level d T U := by
    obtain ⟨V,v,_,x,ex,out⟩ := (first U).mp u
    rcases branch_cover w ee R S T r s z diff V v with sv|tv
    · exact .inl ⟨s.1,x,fun j => (sv e j).trans (ex j),out⟩
    exact .inr ⟨z.1,x,fun j => (tv e j).trans (ex j),out⟩
  have small (A : X → X → Prop) (a : root R A) (F : (X → X → Prop) → Prop)
      (f : binary m R F) : binary d A F := ⟨f.1,fun U u => f.2 U (sub A a U u)⟩
  have lift (A : X → X → Prop) (a : root R A) (F : (X → X → Prop) → Prop) :
      finds d A F → finds m R F := by
    rintro ⟨U,u,h⟩
    exact ⟨U,sub A a U u,h⟩
  have unit (A : X → X → Prop) (p : SameViews Q A) :=
    (branch_identify w ee (views_self Q)).2 e e ee A p
  obtain ⟨_,_,read,pair⟩ := branch_marks w ee t two
  refine ⟨?_,?_,?_⟩
  · intro P fixed cell prod
    exact prod Y Z (left P fixed (fun A U V a => cell A U V (sub S s A a)) prod)
      (right P fixed (fun A U V a => cell A U V (sub T z A a)) prod)
  · intro F f
    obtain ⟨⟨i,bi,y⟩,hy⟩ := ly.1 F (small S s F f)
    obtain ⟨⟨j,bj,u⟩,hu⟩ := rz.1 F (small T z F f)
    obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
    obtain ⟨add,hit⟩ := (pair i j _ _ y u).2.2
    refine ⟨⟨k,branch_bound_add w d m i j k hd dd bi bj ij,add k ij⟩,?_,?_⟩
    · rintro ⟨A,a,p⟩ h
      rcases split A a with l|r
      · exact hy.mp ⟨A,l,p⟩ (hit.mp h).1
      exact hu.mp ⟨A,r,p⟩ (hit.mp h).2
    intro no
    rcases branch_row_cases w i o with io|ne
    · have yes := (read i _ y).2.2.1.mpr io
      exact lift T z F (hu.mpr (fun q => no (hit.mpr ⟨yes,q⟩)))
    exact lift S s F (hy.mpr (fun p => ne ((read i _ y).2.2.1.mp p)))
  intro A a
  have f := branch_table_test w ee m R A a
  rcases split A a with l|v
  · have y := ly.2 A l
    obtain ⟨⟨i,_,u⟩,h⟩ := rz.1 _ (small T z _ f)
    have same : equal Q (Z (equal A)) := by
      rcases branch_row_cases w i o with io|ne
      · exact (unit _ u.1).mp ((read i _ u).2.2.1.mpr io)
      obtain ⟨B,b,eq⟩ := h.mpr (fun p => ne ((read i _ u).2.2.1.mp p))
      exact (diff ((branch_leaf w ee).2 d S T A B l b eq)).elim
    have put := branch_product_congr (Q:=Q) (show equal (Y (equal A)) (Y (equal A)) from
      fun _ _ => Iff.rfl) same
    exact branch_marks_move Q e o t e _ _ y
      (fun i j => (views_right_unit y.1 i j).symm.trans (put i j))
  have u := rz.2 A v
  obtain ⟨⟨i,_,y⟩,h⟩ := ly.1 _ (small S s _ f)
  have same : equal Q (Y (equal A)) := by
    rcases branch_row_cases w i o with io|ne
    · exact (unit _ y.1).mp ((read i _ y).2.2.1.mpr io)
    obtain ⟨B,b,eq⟩ := h.mpr (fun p => ne ((read i _ y).2.2.1.mp p))
    exact (diff ((branch_leaf w ee).2 d S T B A b v (fun x l => (eq x l).symm))).elim
  have put := branch_product_congr (Q:=Q) same (show equal (Z (equal A)) (Z (equal A)) from
    fun _ _ => Iff.rfl)
  have one : equal (ReadThrough Q Q (Z (equal A))) (Z (equal A)) :=
    fun _ _ => views_through u.1 (fun _ => Iff.rfl)
  exact branch_marks_move Q e o t e _ _ u (fun i j => (one i j).symm.trans (put i j))

#print axioms branch_live_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
