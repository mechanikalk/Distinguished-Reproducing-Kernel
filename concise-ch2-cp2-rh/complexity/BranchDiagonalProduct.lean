import BranchTransport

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

/-- Composition multiplies the actual transport tables. The unit test
    after the first operation is the input to the second. -/
theorem branch_transport_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q S) :
    let diag := fun A => ReadThrough Q A (fun i j => A j i)
    ∀ i j, ReadThrough Q (diag R) (diag S) i j ↔ diag (ReadThrough Q R S) i j := by
  intro diag
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,ey,_⟩ := branch_scale w s
  obtain ⟨p,xx,_⟩ := ap_total w x x
  obtain ⟨q,yy,_⟩ := ap_total w y y
  obtain ⟨z,yx,_⟩ := am_total w (branch_action w ee s ey).1 x
  obtain ⟨u,zz,_⟩ := ap_total w z z
  obtain ⟨a,_,ep⟩ := branch_diag_row w ee r ex xx
  obtain ⟨b,_,eq⟩ := branch_diag_row w ee s ey yy
  have ez := branch_product w s ex ey yx
  obtain ⟨c,_,eu⟩ := branch_diag_row w ee (views_product w.1 r s) ez zz
  have qp := branch_pair_move w yy yx yx xx zz
  exact (branch_same_scale w (views_product w.1 a b) c
    (branch_product w b ep eq qp) eu).mpr am_refl

/-- The image consists exactly of the tables admitting symmetric
    continuation. On these tables transport agrees with verification
    by squaring. -/
theorem branch_diagonal_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    respects diag ∧ equal (diag Q) Q ∧
    (∀ R, pos R → equal (diag R) (ReadThrough Q R R)) ∧
    (∀ R, pos R ↔ ∃ T, SameViews Q T ∧ equal (diag T) R) ∧
    ∀ R T, SameViews Q R → root R T → root (diag R) (diag T) := by
  intro equal flip diag pos root respects
  have positive (A : X → X → Prop) (h : SameViews Q A) : pos (diag A) :=
    (branch_transport w ee A h).1
  have congr (A B : X → X → Prop) (a : SameViews Q A) (b : SameViews Q B)
      (h : equal A B) : equal (diag A) (diag B) := by
    obtain ⟨x,ex,_⟩ := branch_scale w a
    obtain ⟨p,xx,_⟩ := ap_total w x x
    have fx : ∀ k, B e k ↔ Q x k := fun k => (h e k).symm.trans (ex k)
    obtain ⟨u,_,ep⟩ := branch_diag_row w ee a ex xx
    obtain ⟨v,_,fp⟩ := branch_diag_row w ee b fx xx
    exact (branch_same_scale w u v ep fp).mpr am_refl
  have fixed (A : X → X → Prop) (h : pos A) : equal (diag A) (ReadThrough Q A A) := by
    obtain ⟨x,ex,_⟩ := branch_scale w h.1
    have star := ro_self w ((branch_hit w ee h.1 ex).mp h.2)
    obtain ⟨p,xx,_⟩ := ap_total w x x
    obtain ⟨u,_,ep⟩ := branch_diag_row w ee h.1 ex xx
    have out := branch_product w h.1 ex ex (branch_axis_pair w star xx)
    exact (branch_same_scale w u (views_product w.1 h.1 h.1) ep out).mpr am_refl
  refine ⟨⟨positive,congr,fun _ _ => branch_transport_product w ee⟩,?_,fixed,?_,?_⟩
  · have eq := fixed Q ⟨views_self Q,e,ee⟩
    exact fun i j => (eq i j).trans (views_through (views_self Q) (fun _ => Iff.rfl))
  · intro R
    constructor
    · intro h
      obtain ⟨_,T,s,t,out,_⟩ := branch_continue w ee h.1 h.2
      exact ⟨T,s,fun i j => (fixed T ⟨s,t⟩ i j).trans (out i j)⟩
    rintro ⟨T,t,eq⟩
    obtain ⟨p,z,hz⟩ := positive T t
    exact ⟨views_congr p eq,z,(eq z z).mp hz⟩
  intro R T r t
  have eq := congr _ R (views_product w.1 t.1 t.1) r t.2
  exact ⟨(positive T t.1).1,fun i j =>
    (branch_transport_product w ee t.1 t.1 i j).trans (eq i j)⟩

#print axioms branch_transport_product
#print axioms branch_diagonal_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
