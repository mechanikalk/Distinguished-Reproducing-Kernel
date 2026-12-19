import BranchFamily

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

variable {A B : X → X → Prop}

/-- The diagonal-contact domain is closed under whole-row composition. -/
theorem branch_positive_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q S) (hr : ∃ i, R i i) (hs : ∃ j, S j j) :
    SameViews Q (ReadThrough Q R S) ∧ ∃ z, ReadThrough Q R S z z := by
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,ey,_⟩ := branch_scale w s
  obtain ⟨u,yx,_⟩ := am_total w (branch_action w ee s ey).1 x
  have p := views_product w.1 r s
  exact ⟨p,(branch_hit w ee p (branch_product w s ex ey yx)).mpr
    (ro_product w ((branch_hit w ee s ey).mp hs) ((branch_hit w ee r ex).mp hr) yx)⟩

/-- Composing two witnesses squares to the composition of the inputs.
    This calculation also applies before imposing any symmetry. -/
theorem branch_product_square (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q S)
    (a : SameViews Q A) (b : SameViews Q B)
    (aa : ∀ i j, ReadThrough Q A A i j ↔ R i j)
    (bb : ∀ i j, ReadThrough Q B B i j ↔ S i j) :
    ∀ i j, ReadThrough Q (ReadThrough Q A B) (ReadThrough Q A B) i j ↔
      ReadThrough Q R S i j := by
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,ey,_⟩ := branch_scale w s
  obtain ⟨p,ep,_⟩ := branch_scale w a
  obtain ⟨q,eq,_⟩ := branch_scale w b
  have pp := (branch_root_scale w ee r ex a ep).mp aa
  have qq := (branch_root_scale w ee s ey b eq).mp bb
  obtain ⟨u,yx,_⟩ := am_total w (branch_action w ee s ey).1 x
  obtain ⟨v,qp,_⟩ := am_total w (ad_axis w qq) p
  exact (branch_root_scale w ee (views_product w.1 r s) (branch_product w s ex ey yx)
    (views_product w.1 a b) (branch_product w b ep eq qp)).mpr
      (rr_square_product w qq pp qp yx)

/-- On the domain determined by symmetric continuation, the unique
    choice necessarily preserves products. -/
theorem branch_compatible (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let Dg := fun R => SameViews Q R ∧ hit R
    ∀ R S, Dg R → Dg S → Dg (ReadThrough Q R S) ∧
      ∀ A B, root R A → root S B → hit A → hit B →
        Dg (ReadThrough Q A B) ∧ root (ReadThrough Q R S) (ReadThrough Q A B) ∧
        ∀ U, root (ReadThrough Q R S) U →
          (hit U ↔ ∀ i j, ReadThrough Q A B i j ↔ U i j) := by
  intro root hit Dg R S r s
  have rs := branch_positive_product w ee r.1 s.1 r.2 s.2
  refine ⟨rs,?_⟩
  intro A B ra sb ha hb
  have ab := branch_positive_product w ee ra.1 sb.1 ha hb
  have prod := branch_product_square w ee r.1 s.1 ra.1 sb.1 ra.2 sb.2
  refine ⟨ab,⟨ab.1,prod⟩,?_⟩
  obtain ⟨_,T,_,_,_,only⟩ := branch_continue w ee rs.1 rs.2
  have tab := (only _ ab.1 prod).mp ab.2
  intro U u
  exact (only U u.1 u.2).trans
    ⟨fun tu i j => (tab i j).symm.trans (tu i j),
     fun h i j => (tab i j).trans (h i j)⟩

#print axioms branch_positive_product
#print axioms branch_product_square
#print axioms branch_compatible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
