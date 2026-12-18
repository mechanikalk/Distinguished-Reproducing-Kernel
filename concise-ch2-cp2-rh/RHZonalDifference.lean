import RHZonalCoordinate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h j k p q r s t u v x y z : X} {sign : Bool}

/-- Write D and G for the two signed diagonals. Multiplication by tv
    takes D to v and G to t. Consequently tv times the signed change
    of squared radius is the change of quadrance. -/
theorem zonal_product_difference (w : rw_marked Q e o f M D P)
    (left : hs_read Q e o sign e x e o q t) (right : hs_read Q e o sign e y e o r v)
    (xx : ap_value Q e o x x s) (yy : ap_value Q e o y y u)
    (sj : IntrinsicSum Q s j u) (qz : IntrinsicSum Q q z r)
    (tv : am_mul Q e o t v p) (jk : hs_sign Q o sign j k) : am_mul Q e o p k z := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨a,sa⟩ := hs_sign_total w sign s
  obtain ⟨b,ak,bu⟩ := hp_sign_sum w sa jk sj
  obtain ⟨d,ea⟩ := add e a
  obtain ⟨g,eb⟩ := add e b
  have dk := defect_assoc w ea ak eb
  obtain ⟨_,qt,dt,_⟩ := (zonal_coordinate w xx sa ea).mp left
  obtain ⟨_,rv,gv,_⟩ := (zonal_coordinate w yy (hs_reverse_sign w bu) eb).mp right
  have rt := ad_axis w tv
  have rv' := ad_axis w (am_reverse w gv)
  have pd := am_compose w (aq_comm w tv rv') (am_reverse w dt) (am_one_right w rv')
  have pg := am_compose w tv (am_reverse w gv) (am_one_right w rt)
  obtain ⟨m,pk,_⟩ := am_total w (ad_axis w pd) k
  have vm := ag_distrib w dk pd pk pg
  obtain ⟨_,qm⟩ := add q m
  have eq := group.cancel (an_swap w (defect_assoc w qm (an_swap w vm) qt)) (an_swap w rv) am_refl
  exact am_move w pk am_refl am_refl (group.cancel qm qz eq)

/-- The factor h = εtv is defined also on the diagonal, where it is
    εt². The equation h(u−s) = r−q never divides by a change in radius. -/
theorem zonal_difference (w : rw_marked Q e o f M D P)
    (left : hs_read Q e o sign e x e o q t) (right : hs_read Q e o sign e y e o r v)
    (xx : ap_value Q e o x x s) (yy : ap_value Q e o y y u)
    (sj : IntrinsicSum Q s j u) (qz : IntrinsicSum Q q z r)
    (tv : am_mul Q e o t v p) (ph : hs_sign Q o sign p h) : am_mul Q e o h j z := by
  obtain ⟨k,jk⟩ := hs_sign_total w sign j
  have pk := zonal_product_difference w left right xx yy sj qz tv jk
  have rk := hs_sign_axis w (az_diff_axis w xx.1 yy.1 sj) jk
  exact signed_product_cancel w (ad_axis w pk) rk pk ph (hs_reverse_sign w jk)

/-- Construct both forms of the difference from two actual readings.
    The factor is nonzero, so the radial coordinate separates squared
    radii on either face wherever the signed readings exist. -/
theorem zonal_difference_total (w : rw_marked Q e o f M D P)
    (left : hs_read Q e o sign e x e o q t) (right : hs_read Q e o sign e y e o r v) :
    ∃ s u d g j z p h n k, ap_value Q e o x x s ∧ ap_value Q e o y y u ∧
      hs_pair Q e o sign e x e x d ∧ hs_pair Q e o sign e y e y g ∧
      IntrinsicSum Q s j u ∧ IntrinsicSum Q q z r ∧ am_mul Q e o t v p ∧
      hs_sign Q o sign p h ∧ ¬ SameRow Q h o ∧ am_mul Q e o h j z ∧
      am_mul Q e o d g n ∧ hs_sign Q o sign j k ∧ am_mul Q e o n z k ∧
      (SameRow Q s u ↔ SameRow Q q r) := by
  obtain ⟨s,a,d,xx,sa,ea,_,_,dt,_⟩ := zonal_origin w left
  obtain ⟨u,b,g,yy,ub,eb,_,_,gv,_⟩ := zonal_origin w right
  have group := an_group w
  obtain ⟨j,sj⟩ := group.reversible.onto s u
  obtain ⟨z,qz⟩ := group.reversible.onto q r
  obtain ⟨p,tv,_⟩ := am_total w (ad_axis w (am_reverse w dt)) v
  obtain ⟨h,ph⟩ := hs_sign_total w sign p
  obtain ⟨n,dg,_⟩ := am_total w (ad_axis w dt) g
  obtain ⟨k,jk⟩ := hs_sign_total w sign j
  have np := aq_quad w dt gv dg tv am_one_left
  have nh := fun zero => am_one_live w ((am_zero w np).mpr (.inr ((hs_sign_zero w ph).mp zero)))
  have hj := zonal_difference w left right xx yy sj qz tv ph
  have pk := zonal_product_difference w left right xx yy sj qz tv jk
  obtain ⟨_,nz,_⟩ := am_total w (ad_axis w np) z
  have nk := am_move w nz am_refl am_refl (am_rev (am_assoc w np pk am_one_left nz))
  have gap {a b c : X} (ab : IntrinsicSum Q a b c) : SameRow Q a c ↔ SameRow Q b o :=
    ⟨fun same => group.cancel ab (group.reversible.toProbeSum.zero group.origin a).2 (am_rev same),
      fun zero => (rc_add_zero w zero).mp ab⟩
  refine ⟨s,u,d,g,j,z,p,h,n,k,xx,yy,(hs_affine w).mpr ⟨s,a,xx,sa,ea⟩,
    (hs_affine w).mpr ⟨u,b,yy,ub,eb⟩,sj,qz,tv,ph,nh,hj,dg,jk,nk,?_⟩
  exact (gap sj).trans (Iff.trans
    ⟨fun zero => (am_zero w hj).mpr (.inr zero),fun zero => ((am_zero w hj).mp zero).resolve_left nh⟩
    (gap qz).symm)

#print axioms zonal_product_difference
#print axioms zonal_difference
#print axioms zonal_difference_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
