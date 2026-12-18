import RHRadiusWindow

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
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ μ ω : X}

/-- The critical line alone cannot imply TraceDecay. At a limit,
    N(2s−1) is at least (√2−1)². No completeness principle is used. -/
theorem radius_limit (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (dn : NormAt Q e o d n) (near : TraceDecay Q e o S K L s) :
    ∃ l, ro_real_square Q e o l ∧ IntrinsicSum Q γ l n := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨l,gl⟩ := group.reversible.onto γ n
  have pn := ro_diag w (norm_pair_axis w dn)
  have pc := scale.2.2.2.2.2.2
  rcases ro_trichotomy w (ro_difference w (ro_self w pc.1) (ro_self w pn) gl) with
    lo|pl|⟨L,pL,lL⟩
  · exact ⟨l,ro_transport w ro_zero (am_rev lo),gl⟩
  · exact ⟨l,pl.1,gl⟩
  obtain ⟨k,pk,window⟩ := radius_window w dn ⟨L,pL,ro_back w gl lL⟩
  obtain ⟨y,py,_,twice⟩ := gap_radius w pk
  obtain ⟨b,A,B,pb,pa,pB,ba,bb⟩ := gap_min w py pk
  obtain ⟨r,c,z,q,t,D',K',h,T,m,cs,shift,path,nl,el,tt,kb,lt,dist,small⟩ := near b pb
  obtain ⟨f',_,_,_,rf,prod,minus,double,four⟩ := cs
  have rr := ad_axis w prod
  obtain ⟨u,fu⟩ := group.reversible.onto f' r
  have uu := shift_square w rf prod minus double four shift fu
  obtain ⟨x,sx⟩ := group.reversible.onto s r
  have rx := az_diff_axis w rs rr sx
  obtain ⟨_,ns⟩ := scalar_norm w rs
  obtain ⟨_,nr⟩ := scalar_norm w rr
  obtain ⟨X',nx⟩ := scalar_norm w rx
  obtain ⟨j,xj,_⟩ := group.inverse x
  have rj := ro_back w sx xj
  obtain ⟨X'',jx⟩ := scalar_norm w (az_diff_axis w rr rs rj)
  have mu := (residual_distance w ns nr rj jx).mp dist
  have neg : hs_sign Q o false x j := xj
  obtain ⟨a',xs,xa⟩ := id nx
  obtain ⟨b',js,jb⟩ := jx
  obtain ⟨_,ab⟩ := total a' b'
  have zo := am_star_congr w (ap_star_add w xs js xj ab) am_star_zero am_refl
  have sb : hs_sign Q o false a' b' := (ag_rows w am_refl am_refl zo).mp ab
  have jj := signed_product_cancel w rx (am_star_axis w (am_star_rev w xs)) xa neg sb
  have same := am_trans mu (am_congr w jb jj am_refl am_refl)
  obtain ⟨Y,xx⟩ := total x x
  obtain ⟨R,yn⟩ := scalar_norm w (an_sum_axis w rx rx xx)
  have low := gap_raise w pa ba (ro_lt_rows w small same am_refl)
  have sm := twice x x Y X' X' R xx nx nx yn low low
  obtain ⟨v,un⟩ := scalar_norm w (ad_axis w uu)
  obtain ⟨p,F,vk,pF,pf⟩ := window Y u R v (gap_change w rf fu sa ad sx xx) yn un sm
  obtain ⟨U,kB,_⟩ := am_total w (ad_axis w kb) B
  obtain ⟨V,kk,_⟩ := am_total w (ad_axis w kb) k
  have step := ag_distrib w bb kb kB kk
  have pk' := ro_add w (ro_unit w).1 (ro_diag w (norm_pair_axis w nl)) el
  exact False.elim (radius_bound w hi eq k' l' scale uu un path nl el tt pk vk pF pf kk
    (gap_raise w (ro_product w pk' pB kB) step lt))

#print axioms radius_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
