import OPCoverInputs

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Exclude all returns at the selected inputs. The first encounter
    works for every turn and the exclusions hold for every motion
    realizing any first mark at this same input. -/
theorem op_cover_motions (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ h x, rc_count Q e o h ∧ Smaller Q e o b h ∧ rc_count Q e o x ∧
      ∀ (S : X → Prop) a u, OPRowProduct Q e o S a u → Within Q e o a h →
        (∀ t, S t → Within Q e o t x) →
      ∃ y p n r, rc_count Q e o y ∧ Smaller Q e o h y ∧ Within Q e o y x ∧
        CountEven Q e o y ∧ am_mul Q e o p b r ∧ (Smaller Q e o r n ∨ SameRow Q n p) ∧
        ∀ j, Turn Q e o j → OPFirstRow Q e o j y p ∧ OPColumnReturn Q e j y n ∧
          (OPColumnReturn Q e j y p ↔ OPCenterAgreement Q e o y) ∧
          ∀ q A B, OPFirstRow Q e o j y q → pmv_pair Q A B → A e q →
            ∀ t i s, S t → Turn Q e o i → OPColumnReturn Q e i t s →
              ¬ RowMoved Q (rc_count Q e o) A s := by
  obtain ⟨h,x,c,k,l,hh,bh,hx,xx,ck,kl,choose⟩ := op_cover_first w hb
  refine ⟨h,x,hh,bh,hx,?_⟩
  intro S a u prod ah bound
  have hc := count_mul w hx hx xx
  have hk := rc_succ hc ck
  obtain ⟨d,_,ka,_⟩ := rpow_total w (cd_axis w hk) (op_row_counts w prod).1
  obtain ⟨v,hv,nv,vd,all⟩ := op_cover_inputs w hx xx ck prod bound ka
  have vl := within_trans w vd (op_delete_pad w hk (roc_live w hc ck) ka ah kl)
  obtain ⟨y,p,c',n,q,hy,sy,yx,even,yy,ce,hp,yp,miss,_,pq,first,cut⟩ := choose v hv nv vl
  obtain ⟨r,_,pb⟩ := cd_mul w hp.1 hb
  refine ⟨y,p,n,r,hy,sy,yx,even,pb,?_,?_⟩
  · rcases cut with bq|⟨np,_⟩
    · exact .inl (op_growth_three_scale w hp.1 hp.2.1 bq pb pq)
    exact .inr np
  intro j hj
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w sy ⟨h,hh,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  refine ⟨first j hj,(op_column_return w hj hy yy ce n).mpr am_refl,
    (op_first_row_whole w hj hy yy ce (first j hj)).trans
      (op_center_agreement w hj hy ny even yy ce).symm,?_⟩
  intro q' A B other pair eq t i s hit hi ret moved
  have qp := op_first_row_unique w hj hj hy ny even other (first j hj)
  have ps := cd_move w ((count_image_action w pair eq s).mp moved) qp am_refl
  exact miss (cd_trans w ps (all t i s hit hi ret))

#print axioms op_cover_motions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
