import RHMultiples
import RHDescent
import RHRound
import RHRadius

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

/-- Round both coordinates against one nonzero count d. In these units
    the squared error is strictly smaller than d². -/
theorem round_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d m) :
    ∃ q p r n, Gaussian Q e o i q ∧ am_mul Q e o d q p ∧ IntrinsicSum Q p r z ∧
      NormAt Q e o r n ∧ Smaller Q e o n m := by
  obtain ⟨x,y,v,hx,hy,iy,xv⟩ := hz
  obtain ⟨a,b,c,u,t,j,ha,da,bc,hc,hu,ht,hj,ut,uj,sign⟩ := whole_round w hx hd nd
  obtain ⟨a',b',c',u',t',j',ha',da',bc',hc',hu',ht',hj',ut',uj',sign'⟩ :=
    whole_round w hy hd nd
  have plus := (an_group w).reversible.toProbeSum.total
  have ri := ad_axis w iy
  have rd := ad_axis w dd
  obtain ⟨k,ia,_⟩ := am_total w ri a'
  obtain ⟨l,ib,_⟩ := am_total w ri b'
  obtain ⟨s,ic,_⟩ := am_total w ri c'
  obtain ⟨h,id',_⟩ := am_total w ri d
  have dk := az_exchange w id' (aq_comm w id' rd) da' ia ib
  obtain ⟨q,ak⟩ := plus a k
  obtain ⟨p,dq,_⟩ := am_total w rd q
  obtain ⟨r,cs⟩ := plus c s
  have pr := raq_medial w bc (ag_distrib w bc' ib ic iy) (ag_distrib w ak da dk dq) cs xv
  obtain ⟨g,cc,_⟩ := am_total w (am_star_axis w (whole_real w hc)) c
  obtain ⟨g',cc',_⟩ := am_total w (am_star_axis w (whole_real w hc')) c'
  obtain ⟨n,gg⟩ := plus g g'
  have small := small_sum w (whole_square w hc cc) (whole_square w hc' cc')
    (square_small w hd nd hu ht hj ut uj sign cc dd)
    (square_small w hd nd hu' ht' hj' ut' uj' sign' cc' dd) gg
  exact ⟨q,p,r,n,⟨a,a',k,ha,ha',ia,ak⟩,dq,pr,(norm_squares w hi hc hc' ic cs cc cc' gg).1,small⟩

/-- Divide a by b by rounding b* a against the internal count N(b).
    The equality and strict bound are on the original scalar axis. -/
theorem gaussian_division (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ha : Gaussian Q e o i a) (hb : Gaussian Q e o i b) (nb : ¬ SameRow Q b o)
    (bd : NormAt Q e o b d) (hd : rc_count Q e o d) :
    ∃ q p r n, Gaussian Q e o i q ∧ am_mul Q e o b q p ∧ IntrinsicSum Q p r a ∧
      Gaussian Q e o i r ∧ NormAt Q e o r n ∧ rc_count Q e o n ∧ Smaller Q e o n d := by
  have nd := fun h => nb ((norm_zero w bd).mp h)
  obtain ⟨c,bc,prod⟩ := bd
  have hc := gaussian_star w hi hb bc
  have cb := aq_comm w prod (gaussian_axis w hc)
  have cd : NormAt Q e o c d := ⟨b,am_star_rev w bc,cb⟩
  have rd := am_star_axis w (rc_self w hd)
  obtain ⟨z,ca,_⟩ := am_total w (ad_axis w cb) a
  obtain ⟨m,dd,_⟩ := am_total w rd d
  obtain ⟨q,u,v,t,hq,dq,uv,vt,small⟩ :=
    round_pair w hi (gaussian_mul w hi hc ha ca) hd nd dd
  have g := an_group w
  obtain ⟨p,bq,_⟩ := am_total w (ad_axis w prod) q
  obtain ⟨s,ps,_⟩ := g.inverse p
  obtain ⟨r,as'⟩ := g.reversible.toProbeSum.total a s
  have pr := an_swap w (ro_back w as' (an_swap w ps))
  have hr := linear_remainder w (lattice_linear w hi) ha hb hq bq pr
  obtain ⟨n,rn,hn⟩ := gaussian_norm w hi hr
  obtain ⟨j,cp,_⟩ := am_total w (ad_axis w cb) p
  obtain ⟨k,cr,_⟩ := am_total w (ad_axis w cb) r
  have cu := am_move w cp am_refl am_refl (am_rev (am_assoc w cb bq dq cp))
  have kv := g.cancel (ag_distrib w pr cu cr ca) uv am_refl
  have dt := norm_mul w cd rn (am_move w cr am_refl am_refl kv) vt
  exact ⟨q,p,r,n,hq,bq,pr,hr,rn,hn,smaller_cancel w hn hd hd dt dd small⟩

#print axioms round_pair
#print axioms gaussian_division
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
