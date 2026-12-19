import BranchTurn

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

variable {r p : X}

/-- The positive square root is unique up to rows. -/
theorem branch_positive_eq (w : rw_marked Q e o f M D P)
    (ha : ro_positive Q e o a) (hb : ro_positive Q e o b)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y) (xy : SameRow Q x y) :
    SameRow Q a b := by
  rcases rr_square_split w (am_move w aa am_refl am_refl xy) bb with same|neg
  · exact same
  exact (ha.2 (ro_proper w ha.1 hb.1 neg).1).elim

theorem branch_positive_root (w : rw_marked Q e o f M D P)
    (hx : ro_positive Q e o x) :
    ∃ a, ro_positive Q e o a ∧ am_mul Q e o a a x := by
  obtain ⟨a,h,aa⟩ := branch_real_root w hx.1
  exact ⟨a,⟨h,fun z => hx.2 ((am_zero w aa).mpr (.inl z))⟩,aa⟩

/-- The diagonal on the axis is the product with the adjoint. -/
theorem branch_axis_pair (w : rw_marked Q e o f M D P)
    (xu : am_star Q e o x u) (xx : ap_value Q e o x x b) :
    am_mul Q e o x u b := by
  have ax := am_star_axis w xu
  obtain ⟨c,xc,_⟩ := am_total w ax u
  have ac := am_closed w xc (am_star_axis w (am_star_rev w xu))
  have diag := aq_norm w (ap_scalar w am_unit) (am_one_right w ax) xu xc (am_one_right w ac)
  exact am_move w xc am_refl am_refl (ap_unique w diag xx)

/-- With r the positive square root of the input diagonal, set y = x + r.
    The same p = y + y* satisfies both y² = xp and yy* = rp.
    These equalities also hold when y vanishes. -/
theorem branch_balance (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e x) (xx : ap_value Q e o x x b)
    (hr : ro_positive Q e o r) (rr : am_mul Q e o r r b) (xr : IntrinsicSum Q x r y)
    (yz : am_star Q e o y z) (tr : IntrinsicSum Q y z p) :
    (∃ q, am_mul Q e o y y q ∧ am_mul Q e o x p q) ∧
    (∃ c, ap_value Q e o y y c ∧ am_mul Q e o p r c) ∧
    (¬ SameRow Q y o → ro_positive Q e o p) := by
  have g := an_group w
  have ar := ad_axis w rr
  have ay := am_star_axis w yz
  have az := am_star_axis w (am_star_rev w yz)
  have ap := an_sum_axis w ay az tr
  obtain ⟨u,_,xu,_⟩ := am_star_total w ax
  obtain ⟨v,ur⟩ := g.reversible.toProbeSum.total u r
  have vz := am_star_congr w (ap_star_add w xu (ro_self w hr.1) xr ur) yz am_refl
  obtain ⟨h,xh,_⟩ := am_total w ax r
  obtain ⟨m,xm,_⟩ := am_total w ax z
  obtain ⟨l,rl,_⟩ := am_total w ar y
  have bm := ag_distrib w ((ag_rows w am_refl am_refl vz).mp ur)
    (branch_axis_pair w xu xx) xh xm
  have ml := g.comm bm (ag_distrib w xr (aq_comm w xh ar) rr rl)
  have rm := am_move w rl am_refl am_refl (am_rev ml)
  obtain ⟨j,xj,_⟩ := am_total w ax y
  obtain ⟨q,yq,_⟩ := am_total w ay y
  obtain ⟨t,xt,_⟩ := am_total w ax p
  have tq := g.single (ag_distrib w tr xj xm xt) (ad_right w g xr xj rm yq)
  obtain ⟨c,yy,_⟩ := ap_total w y y
  obtain ⟨k,rk,_⟩ := am_total w ar z
  obtain ⟨a,ra,_⟩ := am_total w ar p
  have ac := g.single (ag_distrib w tr rm rk ra)
    (ad_right w g xr xm rk (branch_axis_pair w yz yy))
  have pc := aq_comm w (am_move w ra am_refl am_refl ac) ap
  refine ⟨⟨q,yq,am_move w xt am_refl am_refl tq⟩,⟨c,yy,pc⟩,?_⟩
  intro live
  refine ⟨ro_quot w hr.1 (ro_diag w yy) hr.2 pc,?_⟩
  intro po
  have co := (am_zero w pc).mpr (.inl po)
  exact live ((am_is_zero w).mp (aq_null w (ap_compat w yy am_refl am_refl co)))

#print axioms branch_positive_eq
#print axioms branch_positive_root
#print axioms branch_axis_pair
#print axioms branch_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
