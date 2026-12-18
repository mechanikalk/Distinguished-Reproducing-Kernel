import RHCubeBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Conditions proved below on the four raw entries of a returned table.
    The comparison is a determinant of order two. -/
def CellBound (Q : X → X → Prop) (e o x y i j a b : X) :=
  ro_positive Q e o i ∧ ro_positive Q e o j ∧ am_star Q e o a b ∧
    (SameRow Q x y → SameRow Q a i) ∧
    ∃ r s g, am_mul Q e o i j r ∧ am_mul Q e o a b s ∧
      IntrinsicSum Q s g r ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q x y)

theorem affine_cube_rows (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x m) (xy : hs_pair Q e o sign e x e y u)
    (mi : hs_cube Q e o m i) (ua : hs_cube Q e o u a) (same : SameRow Q x y) :
    SameRow Q a i := by
  have um := hs_unique w xy (hs_move w xx am_refl am_refl am_refl same)
  obtain ⟨_,mm,mp⟩ := mi
  obtain ⟨_,uu,up⟩ := ua
  exact am_congr w up mp um (am_congr w uu mm um um)

theorem compact_cells (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (di : K x x i) (dj : K y y j) (ma : K x y a) (mb : K y x b) :
    CellBound Q e o x y i j a b := by
  obtain ⟨m,xx,mi⟩ := (hs_compact w).mp ((k' _ _ _).mp di)
  obtain ⟨n,yy,nj⟩ := (hs_compact w).mp ((k' _ _ _).mp dj)
  obtain ⟨u,xy,ua⟩ := (hs_compact w).mp ((k' _ _ _).mp ma)
  obtain ⟨v,yx,vb⟩ := (hs_compact w).mp ((k' _ _ _).mp mb)
  have pm := compact_positive w xx
  have pn := compact_positive w yy
  have uv := hs_adjoint w xy yx
  obtain ⟨p,mn,_⟩ := am_total w (hs_axis w xx) n
  obtain ⟨q,prod,_⟩ := am_total w (hs_axis w xy) v
  obtain ⟨r,ij,_⟩ := am_total w (cube_input w mi).2 j
  obtain ⟨s,ab,_⟩ := am_total w (cube_input w ua).2 b
  obtain ⟨h,add,nh,eq⟩ := form_cauchy w xx yy pn.2 xy yx mn prod
  obtain ⟨g,sg,ng,gh⟩ := cube_loss w (rr_norm w uv prod) (ro_times w pm pn mn)
    (hs_cube_product w ua vb prod ab) (hs_cube_product w mi nj mn ij) add nh
  exact ⟨cube_positive w mi pm,cube_positive w nj pn,cube_adjoint w uv ua vb,
    affine_cube_rows w xx xy mi ua,r,s,g,ij,ab,sg,ng,gh.trans (eq.trans (affine_multiple w))⟩

theorem partner_factor (w : rw_marked Q e o f M D P)
    (bx : rball Q e o x) (by' : rball Q e o y) (h : ac_partner Q e o x y a) :
    ∃ u p, hs_pair Q e o false e x e y u ∧ hs_cube Q e o u p ∧ am_mul Q e o p a e := by
  obtain ⟨u,p,xy,up,h⟩ := (hs_partner w).mp h
  rcases h with ⟨po,_⟩|pa
  · exact False.elim (rball_avoid w bx by'
      ((hs_boundary w).mp ((hs_zero w xy).mp ((hs_cube_zero w up).mp po))))
  exact ⟨u,p,xy,up,pa⟩

theorem partner_cells (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (di : L x x i) (dj : L y y j) (ma : L x y a) (mb : L y x b) :
    CellBound Q e o x y i j a b := by
  obtain ⟨m,I,xx,mi,ii⟩ := partner_factor w bx bx ((l' _ _ _).mp di)
  obtain ⟨n,J,yy,nj,jj⟩ := partner_factor w by' by' ((l' _ _ _).mp dj)
  obtain ⟨u,A,xy,ua,aa⟩ := partner_factor w bx by' ((l' _ _ _).mp ma)
  obtain ⟨v,B,yx,vb,bb⟩ := partner_factor w by' bx ((l' _ _ _).mp mb)
  have pm := (hs_ball w xx).mp bx
  have pn := (hs_ball w yy).mp by'
  have uv := hs_adjoint w xy yx
  obtain ⟨p,mn,_⟩ := am_total w (hs_axis w xx) n
  obtain ⟨q,prod,_⟩ := am_total w (hs_axis w xy) v
  obtain ⟨R,mix,_⟩ := am_total w (ad_axis w ii) J
  obtain ⟨S,alt,_⟩ := am_total w (ad_axis w aa) B
  obtain ⟨r,ij,_⟩ := am_total w (ad_axis w (am_reverse w ii)) j
  obtain ⟨s,ab,_⟩ := am_total w (ad_axis w (am_reverse w aa)) b
  obtain ⟨h,add,nh,eq⟩ := ball_cauchy w bx xx yy xy yx mn prod
  have pq := ro_times w pm pn mn
  have pr := hs_cube_product w mi nj mn mix
  obtain ⟨k,rk,nk,kh⟩ := cube_loss w pq.1 (ro_rise w nh pq (an_swap w add))
    pr (hs_cube_product w ua vb prod alt) add nh
  obtain ⟨g,sg,ng,gk⟩ := inverse_loss w (cube_positive w pr pq)
    (aq_quad w ii jj mix ij am_one_left) (aq_quad w aa bb alt ab am_one_left) rk nk
  exact ⟨inverse_positive w (cube_positive w mi pm) ii,inverse_positive w (cube_positive w nj pn) jj,
    inverse_adjoint w (cube_adjoint w uv ua vb) aa bb,
    fun same => ac_recip_unique w (.inr aa) (.inr ii) (affine_cube_rows w xx xy mi ua same),
    r,s,g,ij,ab,sg,ng,gk.trans (kh.trans eq)⟩

#print axioms CellBound
#print axioms affine_cube_rows
#print axioms compact_cells
#print axioms partner_factor
#print axioms partner_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
