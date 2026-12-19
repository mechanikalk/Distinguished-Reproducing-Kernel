import BranchFactor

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

/-- The same first table can be cancelled from two whole-row products. -/
theorem branch_cancel_table (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q S) (t : SameViews Q T)
    (eq : ∀ i j, ReadThrough Q R S i j ↔ ReadThrough Q R T i j) :
    ∀ i j, S i j ↔ T i j := by
  obtain ⟨a,ea,_⟩ := branch_scale w r
  obtain ⟨b,eb,_⟩ := branch_scale w s
  obtain ⟨c,ec,_⟩ := branch_scale w t
  obtain ⟨ax,nz,_⟩ := branch_action w ee r ea
  obtain ⟨u,ba,_⟩ := am_total w (branch_action w ee s eb).1 a
  obtain ⟨v,ca,_⟩ := am_total w (branch_action w ee t ec).1 a
  have uv := (branch_same_scale w (views_product w.1 r s) (views_product w.1 r t)
    (branch_product w s ea eb ba) (branch_product w t ea ec ca)).mp eq
  exact (branch_same_scale w s t eb ec).mpr
    ((am_cancel w nz (aq_comm w ba ax) (aq_comm w ca ax)).mpr uv)

/-- The value at the identity is forced by composing it with itself. -/
theorem branch_read_unit (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    ∀ F, respects F → equal (F Q) Q := by
  intro equal pos respects F h
  have q := views_self Q
  have a := (h.1 Q q).1
  have b := h.2.2 Q Q q q
  have c := h.2.1 _ Q (views_product w.1 q q) q
    (fun _ _ => views_through q (fun _ => Iff.rfl))
  refine branch_cancel_table w ee a a q ?_
  intro i j
  exact (b i j).trans ((c i j).trans (views_right_unit a i j).symm)

/-- Every positive reading respecting composition passes through
    verification at any recovered power. The induction also constructs
    each intermediate table, without a preselected sequence. -/
theorem branch_read_power (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ F, respects F → ∀ d R T, level d R T → level d (F R) (F T) := by
  intro equal pos move respects stage level F law d R T lev
  obtain ⟨r,x,ex,t,a,ea,ax⟩ := lev
  obtain ⟨b,eb,_⟩ := branch_scale w (law.1 T t).1
  have ab := (branch_action w ee (law.1 T t).1 eb).1
  have lift : ∃ U y, SameViews Q U ∧ move U e x ∧ move (F U) e y ∧ rpow_at Q e o b d y := by
    refine rpow_induct ax (fun k z =>
      ∃ U y, SameViews Q U ∧ move U e z ∧ move (F U) e y ∧ rpow_at Q e o b k y) ?_ ?_
    · intro k z ko ze
      exact ⟨Q,e,views_self Q,am_rev ze,branch_read_unit w ee F law e,
        rpow_move w (rpow_zero ab) am_refl (am_rev ko) am_refl⟩
    intro i j u v _ ih step au
    obtain ⟨A,y,s,eu,ey,power⟩ := ih
    obtain ⟨z,byz,_⟩ := am_total w ab y
    have ez := branch_product w (law.1 T t).1 ey eb byz
    have pr := law.2.2 A T s t
    exact ⟨ReadThrough Q A T,z,views_product w.1 s t,branch_product w t eu ea au,
      fun l => (pr e l).symm.trans (ez l),rpow_succ power step byz⟩
  obtain ⟨U,y,u,fx,fy,by'⟩ := lift
  have ur := (branch_same_scale w u r fx ex).mpr am_refl
  have eq := law.2.1 U R u r ur
  exact ⟨(law.1 R r).1,y,fun i => (eq e i).symm.trans (fy i),(law.1 T t).1,b,eb,by'⟩

#print axioms branch_cancel_table
#print axioms branch_read_unit
#print axioms branch_read_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
