import BranchMirror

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

/-- The unit row of a same-view table acts by a nonzero scalar. -/
theorem branch_action (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (ea : ∀ t, R e t ↔ Q a t) :
    Aligned Q e a ∧ ¬ SameRow Q a o ∧
    ∀ x y, (∀ i, R x i ↔ Q y i) ↔ am_mul Q e o a x y := by
  obtain ⟨i,hit⟩ := (branch_identify w ee r).1
  obtain ⟨b,eb,map⟩ := branch_scale w r
  have ab : SameRow Q a b := fun t => (ea t).symm.trans (eb t)
  have ax := ad_axis w ((map e a).mp ea)
  refine ⟨am_along ax (am_rev ab),fun z => ra_origin w i ((z i).mp ((ea i).mp hit)),?_⟩
  exact fun x y => (map x y).trans
    ⟨fun h => am_move w h (am_rev ab) am_refl am_refl,
     fun h => am_move w h ab am_refl am_refl⟩

/-- Exchanging the original row and column tests acts by the recovered
    adjoint on the unit row. -/
theorem branch_transpose (w : rw_marked Q e o f M D P)
    (r : SameViews Q R) (ea : ∀ t, R e t ↔ Q a t) (ab : am_star Q e o a b) :
    SameViews Q (fun i j => R j i) ∧ ∀ t, R t e ↔ Q b t := by
  refine ⟨views_reverse (views_congr (views_reverse (views_transpose r))
    (fun _ _ => ⟨w.1 _ _,w.1 _ _⟩)),?_⟩
  intro t
  obtain ⟨u,tu⟩ := views_row (views_reverse r) t
  have at' := am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 r)) ea tu
  have be := am_one_right w (am_star_axis w (am_star_rev w ab))
  exact (tu e).trans ((am_adjoint w ab at' be).trans ⟨w.1 _ _,w.1 _ _⟩)

/-- Transpose symmetry tests whether the scalar is fixed. -/
theorem branch_symmetric (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (ea : ∀ t, R e t ↔ Q a t) :
    (∀ i j, R i j ↔ R j i) ↔ am_star Q e o a a := by
  obtain ⟨b,_,ab,_⟩ := am_star_total w (branch_action w ee r ea).1
  obtain ⟨s,eb⟩ := branch_transpose w r ea ab
  exact (branch_same_scale w r s ea eb).trans
    ⟨fun h => am_star_move w ab am_refl (am_rev h),fun h => am_star_congr w h ab am_refl⟩

/-- A diagonal contact in the table itself is stronger than symmetry.
    For the converse construct an actual contact at the inverse of a
    fixed square root of the observed scalar. -/
theorem branch_hit (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (ea : ∀ t, R e t ↔ Q a t) :
    (∃ z, R z z) ↔ ro_real_square Q e o a := by
  obtain ⟨_,live,map⟩ := branch_action w ee r ea
  constructor
  · rintro ⟨z,hit⟩
    obtain ⟨c,b,diag,cb,nz,_,mc,_⟩ := branch_level w ee r hit
    have ca := am_congr w (am_one_right w (ad_axis w cb)) ((mc e a).mp ea) am_refl am_refl
    exact ro_transport w (ro_quot w (ro_diag w diag) (ro_unit w).1 nz cb) ca
  rintro ⟨b,star,bb⟩
  have nb : ¬ SameRow Q b o := fun h => live ((am_zero w bb).mpr (.inl h))
  have be := am_one_right w (ad_axis w bb)
  obtain ⟨z,_,_,_,bz,_⟩ := am_inverse w (ad_axis w bb) nb
  have az := am_compose w bb bz be
  exact ⟨z,((map z b).mpr az z).mpr ((am_adjoint w star be bz).mpr ee)⟩

#print axioms branch_action
#print axioms branch_transpose
#print axioms branch_symmetric
#print axioms branch_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
