import SignedMatch
import ReturnOrderPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Two self-adjoint bases with the same cube agree. If they were
    different then their product would be the square of their sum.
    Expanding that square leaves three nonnegative terms adding to zero. -/
theorem hs_real_cube (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b r) : SameRow Q a b := by
  rcases hs_row_cases w a b with eq|ne
  · exact eq
  have group := an_group w
  have ra := am_star_axis w sa
  have rb := am_star_axis w sb
  obtain ⟨k,rk,sum,_⟩ := ah_sum w ra rb
  obtain ⟨p,ab,_⟩ := am_total w ra b
  have kk := hs_equal_cubes w h g ne am_refl sum ab
  have sq : ro_real_square Q e o p := ⟨k,ap_star_add w sa sb sum sum,kk⟩
  obtain ⟨u,aa,_⟩ := am_total w ra a
  obtain ⟨v,bb,_⟩ := am_total w rb b
  obtain ⟨i,ak,_⟩ := am_total w ra k
  obtain ⟨j,bk,_⟩ := am_total w rb k
  have pu := an_swap w (ag_distrib w sum aa ab ak)
  have pv := ag_distrib w sum (aq_comm w ab rb) bb bk
  have ij := ad_right w group sum ak bk kk
  obtain ⟨t,uj⟩ := group.reversible.toProbeSum.total u j
  have zero := group.cancel (az_rotate w pu uj ij) (group.reversible.toProbeSum.zero group.origin p).2 am_refl
  have vb : ro_real_square Q e o v := ⟨b,sb,bb⟩
  obtain ⟨uo,jo⟩ := ro_proper w ⟨a,sa,aa⟩ (ro_add w sq vb pv) ((ag_rows w am_refl am_refl zero).mp uj)
  have vo := (ro_proper w sq vb ((ag_rows w am_refl am_refl jo).mp pv)).2
  exact am_trans (((am_zero w aa).mp uo).elim id id)
    (am_rev (((am_zero w bb).mp vo).elim id id))

theorem hs_fixed_shift (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : ac_shift Q e o a r) (g : ac_shift Q e o b r) : SameRow Q a b := by
  obtain ⟨u,i,eu,uu,ui⟩ := h
  obtain ⟨v,j,ev,vv,vj⟩ := g
  exact (an_group w).cancel eu ev (hs_real_cube w (ap_star_add w am_star_one sa eu eu)
    (ap_star_add w am_star_one sb ev ev) ⟨i,uu,ui⟩ ⟨j,vv,vj⟩)

/-- Cubing commutes with multiplication, at the internally constructed
    exponent obtained by two successor steps from the unit. -/
theorem hs_cube_product (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b s)
    (ab : am_mul Q e o a b c) (rs : am_mul Q e o r s t) : hs_cube Q e o c t := by
  obtain ⟨_,aa,ar⟩ := h
  obtain ⟨_,bb,bs⟩ := g
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,de⟩ := (an_group w).reversible.toProbeSum.total d e
  have rc := am_closed w ab (ad_axis w bb)
  obtain ⟨i,cc,_⟩ := am_total w rc c
  have pa := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) ee aa) de ar
  have pb := rpow_succ (rpow_succ (rpow_one w (ad_axis w bb)) ee bb) de bs
  have pc := (rpow_product w ab pa pb).mpr rs
  exact ⟨i,cc,(rpow_step w (rpow_succ (rpow_one w rc) ee cc) de).mp pc⟩

/-- A scalar sharing its cube with a self-adjoint scalar has the same
    squared norm. This does not assert equality of the scalars. -/
theorem hs_cube_modulus (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (uv : am_star Q e o u v)
    (g : hs_cube Q e o a r) (h : hs_cube Q e o u r)
    (aa : am_mul Q e o a a k) : am_mul Q e o u v k := by
  obtain ⟨i,m,s⟩ := g
  have sr := ac_star_product w sa (ac_star_product w sa sa m m) s s
  obtain ⟨_,uu,ur⟩ := h
  have rv := am_star_axis w (am_star_rev w uv)
  obtain ⟨j,vv,_⟩ := am_total w rv v
  obtain ⟨_,vt,_⟩ := am_total w rv j
  have st := ac_star_product w uv (ac_star_product w uv uv uu vv) ur vt
  have vr := am_move w vt am_refl am_refl (am_star_congr w st sr am_refl)
  obtain ⟨_,rr,_⟩ := am_total w (am_star_axis w sr) r
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w uv) v
  have eq := hs_real_cube w (ro_self w (rr_norm w uv prod)) (ac_star_product w sa sa aa aa)
    (hs_cube_product w ⟨_,uu,ur⟩ ⟨j,vv,vr⟩ prod rr)
    (hs_cube_product w ⟨i,m,s⟩ ⟨i,m,s⟩ aa rr)
  exact am_move w prod am_refl am_refl eq

#print axioms hs_real_cube
#print axioms hs_fixed_shift
#print axioms hs_cube_product
#print axioms hs_cube_modulus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
