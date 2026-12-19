import BranchDiagonalProduct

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

/-- Two positive outputs cannot have the same square unless their
    tables agree. The inputs may use unrelated names. -/
theorem branch_positive_cancel (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q S) (h : ∃ z, R z z) (k : ∃ z, S z z)
    (eq : ∀ i j, ReadThrough Q R R i j ↔ ReadThrough Q S S i j) :
    ∀ i j, R i j ↔ S i j := by
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,ey,_⟩ := branch_scale w s
  obtain ⟨ax,lx,_⟩ := branch_action w ee r ex
  obtain ⟨ay,ly,_⟩ := branch_action w ee s ey
  obtain ⟨p,xx,_⟩ := am_total w ax x
  obtain ⟨q,yy,_⟩ := am_total w ay y
  have pq := (branch_same_scale w (views_product w.1 r r) (views_product w.1 s s)
    (branch_product w r ex ex xx) (branch_product w s ey ey yy)).mp eq
  exact (branch_same_scale w r s ex ey).mpr (branch_positive_eq w
    ⟨(branch_hit w ee r ex).mp h,lx⟩ ⟨(branch_hit w ee s ey).mp k,ly⟩ xx yy pq)

/-- Any witness supplied by local return gives exactly the same
    magnitude. It is the positive root of the transport table. -/
theorem branch_magnitude (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
    ∀ R, SameViews Q R → pos (magnitude R) ∧ root (diag R) (magnitude R) ∧
      (∀ T, root R T → equal (diag T) (magnitude R)) ∧
      (∀ U, root (diag R) U → ((∃ z, U z z) ↔ equal (magnitude R) U)) ∧
      ((∃ z, R z z) ↔ equal (magnitude R) R) := by
  intro equal flip diag pos root magnitude R r
  obtain ⟨law,_,fixed,_,square⟩ := branch_diagonal_product w ee
  obtain ⟨x,axis,_,_,test⟩ := branch_lift w ee r
  obtain ⟨T,v⟩ := supply x axis
  have t := (test T).mp v
  have h := law.1 T t.1
  have sq := square R T r t
  have same (U : X → X → Prop) (u : root R U) : equal (diag T) (diag U) :=
    branch_positive_cancel w ee h.1 (law.1 U u.1).1 h.2 (law.1 U u.1).2
      (fun i j => (sq.2 i j).trans ((square R U r u).2 i j).symm)
  have rep : equal (diag T) (magnitude R) := by
    intro i j
    refine ⟨fun cell => ⟨T,t,cell⟩,?_⟩
    rintro ⟨U,u,cell⟩
    exact (same U u i j).mpr cell
  have p := views_congr h.1 rep
  obtain ⟨z,hz⟩ := h.2
  have hit : ∃ k, magnitude R k k := ⟨z,(rep z z).mp hz⟩
  obtain ⟨a,ea,_⟩ := branch_scale w h.1
  have ma : ∀ k, magnitude R e k ↔ Q a k := fun k => (rep e k).symm.trans (ea k)
  obtain ⟨b,eb,_⟩ := branch_scale w (law.1 R r).1
  have aa := (branch_root_scale w ee (law.1 R r).1 eb h.1 ea).mp sq.2
  have out := (branch_root_scale w ee (law.1 R r).1 eb p ma).mpr aa
  have only (U : X → X → Prop) (u : root (diag R) U) :
      (∃ j, U j j) ↔ equal (magnitude R) U := by
    refine ⟨fun k => branch_positive_cancel w ee p u.1 hit k
      (fun i j => (out i j).trans (u.2 i j).symm),?_⟩
    intro eq
    exact ⟨z,(eq z z).mp ((rep z z).mp hz)⟩
  refine ⟨⟨p,hit⟩,⟨p,out⟩,fun U u i j => (same U u i j).symm.trans (rep i j),only,?_⟩
  constructor
  · intro k
    exact (only R ⟨r,fun i j => (fixed R ⟨r,k⟩ i j).symm⟩).mp k
  intro eq
  exact ⟨z,(eq z z).mp ((rep z z).mp hz)⟩

#print axioms branch_positive_cancel
#print axioms branch_magnitude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
