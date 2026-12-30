import RHResidualSquare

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

/-- Exact error at a fixed parameter, with no boundary condition.
    Write z=d², x=d+d*, n=N(d), k=mn and b=a+mz. Then
    N(b) = (a-k)² + (am)x². Both summands are in the square cone. -/
theorem residual_identity (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pm : ro_real_square Q e o m)
    (dt : am_star Q e o d t) (nd : am_mul Q e o d t n)
    (dd : am_mul Q e o d d z) (sum : IntrinsicSum Q d t x)
    (xx : am_mul Q e o x x r) (zm : am_mul Q e o z m p)
    (ap : IntrinsicSum Q a p b) (nb : NormAt Q e o b h)
    (am : am_mul Q e o a m i) (ir : am_mul Q e o i r j) :
    ∃ k u v, am_mul Q e o n m k ∧ IntrinsicSum Q k u a ∧ am_mul Q e o u u v ∧
      ro_real_square Q e o v ∧ ro_real_square Q e o j ∧ IntrinsicSum Q v j h := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  have sa := ro_self w pa.1
  have sm := ro_self w pm
  have ra := ad_axis w am
  have rm := am_star_axis w sm
  have sx := ap_star_add w dt (am_star_rev w dt) sum (an_swap w sum)
  have rn := am_star_axis w (ro_self w (rr_norm w dt nd))
  obtain ⟨k,nm,_⟩ := am_total w rn m
  have sk := ro_self w (ro_product w (rr_norm w dt nd) pm nm)
  have rk := am_star_axis w sk
  obtain ⟨u,ku⟩ := g.reversible.onto k a
  have su := ro_difference w sk sa ku
  obtain ⟨v,uu,_⟩ := am_total w (am_star_axis w su) u
  obtain ⟨A,aa,_⟩ := am_total w ra a
  obtain ⟨B,kk,_⟩ := am_total w rk k
  obtain ⟨C,ak,_⟩ := am_total w ra k
  obtain ⟨F,AB⟩ := total A B
  obtain ⟨R,mr,_⟩ := am_total w rm r
  have rr := am_closed w xx (ad_axis w xx)
  obtain ⟨_,ar',_⟩ := am_total w ra R
  have ar := am_move w ar' am_refl am_refl (am_rev (am_assoc w am mr ir ar'))
  obtain ⟨q,l,y,pq,pq',pl,ky,ly⟩ :=
    residual_scale w sm dt nd dd sum xx zm nm kk (aq_comm w mr rr)
  obtain ⟨T,al,_⟩ := am_total w ra l
  obtain ⟨U,ay,_⟩ := am_total w ra y
  have ft := residual_translate w sa pq ap pq' aa pl al AB nb
  have uv := plane_gap w (hs_pair_product w sa aa) (hs_pair_product w sk kk)
    ku (hs_pair_product w su uu) (hs_pair_product w sk ak)
    (hs_pair_product w sa (aq_comm w ak rk)) AB (ag_distrib w ky ak ak ay)
  exact ⟨k,u,v,nm,ku,uu,⟨u,su,uu⟩,ro_product w (ro_product w pa.1 pm am) ⟨x,sx,xx⟩ ir,
    az_rotate w (an_swap w uv) (an_swap w (ag_distrib w ly al ay ar)) ft⟩

#print axioms residual_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
