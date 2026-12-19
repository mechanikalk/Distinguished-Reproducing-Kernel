import RHWeakEdge
import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}

/-- A column reproduces the original column evaluated at every
    multiplied argument. This uses only equality of readings. -/
def PullsColumn (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (p x u : X) : Prop :=
  ∀ y v t, am_mul Q e o p y v → (hs_decode Q e K L v x t ↔ hs_decode Q e K L y u t)

/-- Comparing the entire column forces multiplication by the adjoint.
    This applies to every point of the plane, including the blank. -/
theorem pulls_column_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) :
    PullsColumn Q e o K L p x u ↔ am_mul Q e o r x u := by
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  constructor
  · intro col
    obtain ⟨v,rx,_⟩ := am_total w (am_star_axis w (am_star_rev w pr)) x
    have test : ∀ y, ∃ t, ap_value Q e o v y t ∧ ap_value Q e o u y t := by
      intro y
      obtain ⟨b,py,_⟩ := am_total w (am_star_axis w pr) y
      obtain ⟨s,bx,_⟩ := ap_total w b x
      obtain ⟨t,_,st,_⟩ := am_star_total w bx.1
      exact ⟨t,ap_swap w ((adjoint_pairing w pr py rx).mp bx) st,
        ap_swap w (read.mpr ((col y b s py).mp (read.mp bx))) st⟩
    obtain ⟨b,basis,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
    obtain ⟨_,ve,ue⟩ := test e
    obtain ⟨_,vb,ub⟩ := test b
    exact am_move w rx am_refl am_refl (frame_separates w basis ve ue vb ub)
  intro rx y v t py
  exact read.symm.trans ((adjoint_pairing w pr py rx).trans read)

theorem pulls_column_select (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rp : Aligned Q e p) (x : X) : ∃ u, ∀ v, PullsColumn Q e o K L p x v ↔ SameRow Q v u := by
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,unique⟩ := am_total w rr x
  exact ⟨u,fun v => (pulls_column_iff w k' l' pr).trans
    ⟨unique v,fun vu => am_move w rx am_refl am_refl (am_rev vu)⟩⟩

/-- Eliminate both explicit adjoints from the observation. The same
    whole-column equality determines all three transported entries. -/
theorem whole_edge_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rd : Aligned Q e d) (rp : Aligned Q e p) :
    WeakEdge Q e o K L d p x y ξ η t ↔
      ∃ u v a b l j A B, PullsColumn Q e o K L p x u ∧ PullsColumn Q e o K L p ξ v ∧
        IntrinsicSum Q u a y ∧ IntrinsicSum Q v b η ∧
        am_mul Q e o d x l ∧ PullsColumn Q e o K L d ξ j ∧
        hs_decode Q e K L a b A ∧ hs_decode Q e K L l j B ∧ IntrinsicSum Q A B t := by
  constructor
  · rintro ⟨r,u,v,a,b,pr,rx,rv,ua,vb,c,l,j,A,B,dc,dx,cj,ab,lj,add⟩
    exact ⟨u,v,a,b,l,j,A,B,(pulls_column_iff w k' l' pr).mpr rx,
      (pulls_column_iff w k' l' pr).mpr rv,ua,vb,dx,
      (pulls_column_iff w k' l' dc).mpr cj,ab,lj,add⟩
  rintro ⟨u,v,a,b,l,j,A,B,cu,cv,ua,vb,dx,col,ab,lj,add⟩
  obtain ⟨r,_,pr,_⟩ := am_star_total w rp
  obtain ⟨c,_,dc,_⟩ := am_star_total w rd
  exact ⟨r,u,v,a,b,pr,(pulls_column_iff w k' l' pr).mp cu,
    (pulls_column_iff w k' l' pr).mp cv,ua,vb,c,l,j,A,B,dc,dx,
    (pulls_column_iff w k' l' dc).mp col,ab,lj,add⟩

/-- Every scalar gives a single transported column. The incidence
    formula can thus be evaluated with no choice of adjoint or frame. -/
theorem incidence_column_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ p x, Aligned Q e p → ∃ u, ∀ v, PullsColumn Q e o K L p x v ↔ SameRow Q v u) ∧
      ∀ d p x y ξ η t, Aligned Q e d → Aligned Q e p →
        (WeakEdge Q e o K L d p x y ξ η t ↔
          ∃ u v a b l j A B, PullsColumn Q e o K L p x u ∧ PullsColumn Q e o K L p ξ v ∧
            IntrinsicSum Q u a y ∧ IntrinsicSum Q v b η ∧
            am_mul Q e o d x l ∧ PullsColumn Q e o K L d ξ j ∧
            hs_decode Q e K L a b A ∧ hs_decode Q e K L l j B ∧ IntrinsicSum Q A B t)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  exact ⟨fun _ x rp => pulls_column_select w k' l' rp x,fun _ _ _ _ _ _ _ => whole_edge_iff w k' l'⟩

#print axioms PullsColumn
#print axioms pulls_column_iff
#print axioms pulls_column_select
#print axioms whole_edge_iff
#print axioms incidence_column_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
