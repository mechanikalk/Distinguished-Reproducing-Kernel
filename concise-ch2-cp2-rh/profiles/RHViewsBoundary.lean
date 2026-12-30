import RHViewsProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

/-- A common column for all live rows makes every table with the
    same views coincide pointwise with Q. -/
theorem views_rigid {d : X} (sym : ∀ x y, Q x y → Q y x)
    (dense : ∀ x y, Q x y → Q x d) (r : SameViews Q R) (x y : X) : R x y ↔ Q x y := by
  have m := views_paired sym r
  obtain ⟨i,xi⟩ := m.1.1 x
  have ax := (m.1.2.2 xi x).mp (.inl (fun _ => Iff.rfl))
  apply (xi y).trans
  rcases ax with row|disjoint
  · exact row y
  constructor
  · intro iy
    obtain ⟨j,jy⟩ := m.2.1.2.1 y
    exact (disjoint ⟨d,dense x j ((m.2.2 xi jy).mpr iy),dense i y iy⟩).elim
  intro xy
  obtain ⟨j,yj⟩ := m.2.1.1 y
  exact (disjoint ⟨d,dense x y xy,dense i j ((m.2.2 xi yj).mp xy)⟩).elim

theorem views_trivial (sym : ∀ x y, Q x y → Q y x)
    (only : ∀ R, SameViews Q R → ∀ x y, R x y ↔ Q x y) :
    ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y := by
  intro R
  constructor
  · intro r
    refine ⟨Q,views_self Q,fun x y => (only R r x y).trans
      (views_right_unit (views_self Q) x y).symm,?_⟩
    intro S s x y
    exact (views_left_unit x y S s).trans (views_right_unit s x y).symm
  rintro ⟨T,t,sq,_⟩
  exact views_congr (views_product sym t t) (fun x y => (sq x y).symm)

/-- On the four subsets with contact by intersection, even the exact
    family equation, point recognition and every local single-entry
    test hold. The projected pair still gives incompatible readings. -/
theorem views_four :
    let Q (x y : Bool × Bool) := (x.1 = true ∧ y.1 = true) ∨ (x.2 = true ∧ y.2 = true)
    let o := (false,false)
    (∃ e, Q e e) ∧ Origin Q o ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ R, SameViews Q R → ∀ x y, R x y ↔ Q x y) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ∧
    (∀ z x t, Q z t → Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x) ∧
    ¬ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) := by
  intro Q o
  let e := (true,false)
  let d := (true,true)
  have ee : Q e e := .inl ⟨rfl,rfl⟩
  have sym (x y : Bool × Bool) (h : Q x y) : Q y x :=
    h.elim (fun p => .inl ⟨p.2,p.1⟩) (fun p => .inr ⟨p.2,p.1⟩)
  have hit (x y : Bool × Bool) (h : Q x y) : Q x d :=
    h.elim (fun p => .inl ⟨p.1,rfl⟩) (fun p => .inr ⟨p.1,rfl⟩)
  have zero : Origin Q o := fun _ h =>
    h.elim (fun p => Bool.noConfusion p.1) (fun p => Bool.noConfusion p.1)
  have only := fun R => views_rigid (R:=R) sym hit
  obtain ⟨point,fixed,_,_,link,_,_⟩ := before_selection_four
  refine ⟨⟨e,ee⟩,zero,point,fixed,only,views_trivial sym only,?_,?_⟩
  · intro z x t zt
    by_cases zx : (z.1 = true ∧ x.1 = true) ∨ (z.2 = true ∧ x.2 = true)
    · exact .inr ⟨Q,views_self Q,zx⟩
    refine .inl ?_
    intro a za
    refine ⟨fun xa => ?_,fun oa => (zero _ oa).elim⟩
    rcases za with row|apart
    · exact (zx ((row x).mp (sym _ _ xa))).elim
    exact (apart ⟨d,hit _ _ zt,hit _ _ (sym _ _ xa)⟩).elim
  intro ret
  obtain ⟨a,b,z,blank,left,rest⟩ := (ret e e e).mp ee
  exact zero e ((ret e o e).mpr ⟨a,b,z,blank,active_join (active_of_link link) left,rest⟩)

#print axioms views_rigid
#print axioms views_trivial
#print axioms views_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
