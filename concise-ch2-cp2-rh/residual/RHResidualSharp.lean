import RHResidualIdentity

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

variable {l : X}

/-- A strict comparison automatically excludes a zero weight. The proof
    extracts a positive difference in the scalar order after cancelling i. -/
theorem residual_lower (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pm : ro_real_square Q e o m)
    (dt : am_star Q e o d t) (nd : am_mul Q e o d t n)
    (dd : am_mul Q e o d d z) (sum : IntrinsicSum Q d t x)
    (xx : am_mul Q e o x x r) (zm : am_mul Q e o z m p)
    (ap : IntrinsicSum Q a p b) (nb : NormAt Q e o b h)
    (am : am_mul Q e o a m i) (iy : am_mul Q e o i y l)
    (ry : Aligned Q e y) (lt : ro_less Q e o h l) : ro_less Q e o r y := by
  have g := an_group w
  have ri := ad_axis w iy
  obtain ⟨j,ir,_⟩ := am_total w ri r
  obtain ⟨_,_,v,_,_,_,pv,_,vj⟩ := residual_identity w pa pm dt nd dd sum xx zm ap nb am ir
  obtain ⟨u,pu,hu⟩ := lt
  obtain ⟨q,vu⟩ := g.reversible.toProbeSum.total v u
  have pq := ro_rise w pv pu vu
  have jq := az_rotate w (an_swap w vj) vu hu
  obtain ⟨l',rl⟩ := g.reversible.onto r y
  obtain ⟨_,il,_⟩ := am_total w ri l'
  have iq := am_move w il am_refl am_refl (g.cancel (ag_distrib w rl ir il iy) jq am_refl)
  have ni : ¬ SameRow Q i o := fun h => pq.2 ((am_zero w iq).mpr (.inl h))
  have lr := az_diff_axis w (am_closed w xx (ad_axis w xx)) ry rl
  exact ⟨l',⟨ro_quot w (ro_product w pa.1 pm am) pq.1 ni (aq_comm w iq lr),
    fun h => pq.2 ((am_zero w iq).mpr (.inr h))⟩,rl⟩

/-- Sharpness for freely varying work and mass. If y = r + u, u > 0,
    take m = 2 and a = mn + u. The remainder u² is strictly below amu.
    This construction works even when d or its trace is zero. -/
theorem residual_upper (w : rw_marked Q e o f M D P)
    (dt : am_star Q e o d t) (nd : am_mul Q e o d t n)
    (dd : am_mul Q e o d d z) (sum : IntrinsicSum Q d t x)
    (xx : am_mul Q e o x x r) (lt : ro_less Q e o r y) :
    ∃ a m p b h i l, ro_positive Q e o a ∧ ro_positive Q e o m ∧
      am_mul Q e o z m p ∧ IntrinsicSum Q a p b ∧ NormAt Q e o b h ∧
      am_mul Q e o a m i ∧ am_mul Q e o i y l ∧ ro_less Q e o h l := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  obtain ⟨u,pu,ru⟩ := lt
  obtain ⟨m,ee⟩ := total e e
  have pm := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have rm := am_star_axis w (ro_self w pm.1)
  have pn := rr_norm w dt nd
  obtain ⟨k,nm,_⟩ := am_total w (am_star_axis w (ro_self w pn)) m
  have pk := ro_product w pn pm.1 nm
  obtain ⟨a,ku⟩ := total k u
  have pa := ro_rise w pk pu ku
  have ra := am_star_axis w (ro_self w pa.1)
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨p,zm,_⟩ := am_total w rz m
  obtain ⟨b,ap⟩ := total a p
  obtain ⟨h,nb⟩ := scalar_norm w (an_sum_axis w ra (am_closed w zm rm) ap)
  obtain ⟨i,am,_⟩ := am_total w ra m
  have ri := am_closed w am rm
  obtain ⟨j,ir,_⟩ := am_total w ri r
  obtain ⟨l,iy,_⟩ := am_total w ri y
  obtain ⟨k',u',v,nm',ku',uu',_,_,vj⟩ := residual_identity w pa pm.1 dt nd dd sum xx zm ap nb am ir
  have same := g.cancel ((ag_rows w (am_congr w nm' nm am_refl am_refl) am_refl am_refl).mp ku') ku am_refl
  have uu := am_move w uu' same same am_refl
  obtain ⟨c,ka⟩ := total k a
  have pc := ro_rise w pk pa ka
  have uc := az_rotate w (an_swap w ku) ka ((ri_double w ee).mp (aq_comm w am rm))
  obtain ⟨q,cu,_⟩ := am_total w (am_star_axis w (ro_self w pc.1)) u
  obtain ⟨f',iu,_⟩ := am_total w ri u
  have vq := ad_right w g uc uu cu iu
  have pq : ro_positive Q e o q :=
    ⟨ro_product w pc.1 pu.1 cu,fun h => ((am_zero w cu).mp h).elim pc.2 pu.2⟩
  exact ⟨a,m,p,b,h,i,l,pa,pm,zm,ap,nb,am,iy,q,pq,
    defect_assoc w (an_swap w vj) vq (ag_distrib w ru ir iu iy)⟩

#print axioms residual_lower
#print axioms residual_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
