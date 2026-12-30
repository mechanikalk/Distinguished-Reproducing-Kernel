import RHChartReturn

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Pair the chart response to a displacement with a second direction.
    The two chart points may differ. -/
def TangentPair (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v a : X) :=
  ∃ p, FirstResponse Q e o sign x y u p ∧ ap_value Q e o p v a

theorem tangent_axis (_w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) : Aligned Q e a := by
  obtain ⟨_,_,r⟩ := h
  exact r.1

theorem tangent_unique (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign x y u v b) :
    SameRow Q a b := by
  obtain ⟨_,s,r⟩ := h
  obtain ⟨_,t,z⟩ := g
  have same := metric_unique w ((response_iff w).mp s) ((response_iff w).mp t)
  exact ap_unique w (ap_compat w r same am_refl am_refl) z

theorem tangent_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ a, TangentPair Q e o sign x y u v a := by
  obtain ⟨p,up⟩ := metric_solve w base nd u
  obtain ⟨a,pv,_⟩ := ap_total w p v
  exact ⟨a,p,(response_iff w).mpr up,pv⟩

/-- Clearing the two denominators leaves one signed product. -/
theorem tangent_formula (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : TangentPair Q e o sign x y u v a)
    (uv : ap_value Q e o u v b) (uy : ap_value Q e o u y l) (xv : ap_value Q e o x v r)
    (lr : am_mul Q e o l r t) (tm : hs_sign Q o sign t m)
    (dd : am_mul Q e o d d i) (ia : am_mul Q e o i a j) (db : am_mul Q e o d b n) :
    IntrinsicSum Q j m n := by
  obtain ⟨_,first,pv⟩ := h
  obtain ⟨s,ls⟩ := hs_sign_total w sign l
  have rs := hs_sign_axis w uy.1 ls
  obtain ⟨k,sk,_⟩ := am_total w rs r
  have km := hs_sign_unique w (hs_sign_scale w ls (aq_comm w lr xv.1)
    (aq_comm w sk xv.1)) tm am_refl
  exact metric_tensor w base ((response_iff w).mp first) ⟨l,uy,ls⟩ uv xv pv
    dd ia (am_move w sk am_refl am_refl km) db

/-- Swapping both the chart points and directions gives the adjoint.
    This includes Hermitian symmetry on each regular diagonal. -/
theorem tangent_adjoint (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign y x v u b) :
    am_star Q e o a b := by
  obtain ⟨d,xy⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨c,yx⟩ := hs_total w sign am_unit am_unit y x
  have dc := hs_adjoint w xy yx
  have rd := hs_axis w xy
  have rc := hs_axis w yx
  obtain ⟨i,dd,_⟩ := am_total w rd d
  obtain ⟨k,cc,_⟩ := am_total w rc c
  have ik := ac_star_product w dc dc dd cc
  have rk := am_closed w cc rc
  obtain ⟨p,uv,_⟩ := ap_total w u v
  obtain ⟨q,vu,_⟩ := ap_total w v u
  obtain ⟨l,uy,_⟩ := ap_total w u y
  obtain ⟨r,xv,_⟩ := ap_total w x v
  obtain ⟨L,yu,_⟩ := ap_total w y u
  obtain ⟨R,vx,_⟩ := ap_total w v x
  obtain ⟨t,lr,_⟩ := am_total w uy.1 r
  obtain ⟨T,RL,_⟩ := am_total w vx.1 L
  obtain ⟨m,tm⟩ := hs_sign_total w sign t
  obtain ⟨M',TM⟩ := hs_sign_total w sign T
  have mM := hs_sign_star w (am_anti w (ah_symmetric w uy yu)
    (ah_symmetric w xv vx) lr RL) tm TM
  obtain ⟨j,ia,_⟩ := am_total w (am_closed w dd rd) a
  obtain ⟨J,kb,_⟩ := am_total w rk b
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨N',cq,_⟩ := am_total w rc q
  have nN := ac_star_product w dc (ah_symmetric w uv vu) dp cq
  have left := tangent_formula w xy h uv uy xv lr tm dd ia dp
  have right := tangent_formula w yx g vu vx yu RL TM cc kb cq
  obtain ⟨z,_,az,_⟩ := am_star_total w (tangent_axis w h)
  obtain ⟨s,kz,_⟩ := am_total w rk z
  obtain ⟨U,sM⟩ := (an_group w).reversible.toProbeSum.total s M'
  have uN := am_star_congr w (ap_star_add w (ac_star_product w ik az ia kz) mM left sM) nN am_refl
  have sJ := (an_group w).cancel (an_swap w sM) (an_swap w right) uN
  obtain ⟨_,first,_⟩ := g
  have nc := fun zero => ((response_iff w).mp first).1 ((hs_zero w yx).mp zero)
  have nk := fun zero => ((am_zero w cc).mp zero).elim nc nc
  exact am_star_move w az am_refl ((am_cancel w nk kz kb).mpr sJ)

/-- On the compact chart write u = D (p + ⟨p,x⟩x). Then
    ⟨u,p⟩ = D (⟨p,p⟩ + |⟨p,x⟩|²), positive when u is nonzero. -/
theorem tangent_compact (w : rw_marked Q e o f M D P)
    (nu : ¬ SameRow Q u o) (h : TangentPair Q e o true x x u u a) :
    ro_positive Q e o a := by
  obtain ⟨p,first,pu⟩ := h
  obtain ⟨_,d,z,base,tilt,dz⟩ := (response_iff w).mp first
  obtain ⟨l,g,⟨k,px,kl⟩,lx,pg⟩ := tilt
  have kx := am_move w lx (am_rev kl) am_refl am_refl
  have np : ¬ SameRow Q p o := by
    intro po
    have ko := ap_unique w (ap_compat w px po am_refl am_refl) (ap_zero w x)
    have go := (am_zero w kx).mpr (.inl ko)
    have zo := am_trans (am_rev ((rc_add_zero w go).mp pg)) po
    exact nu ((am_zero w dz).mpr (.inr zo))
  obtain ⟨b,pp,_⟩ := ap_total w p p
  have pb : ro_positive Q e o b := ⟨ro_diag w pp,fun zero => np ((ah_anisotropic w pp).mp zero)⟩
  obtain ⟨s,xp,_⟩ := ap_total w x p
  obtain ⟨m,ks,_⟩ := am_total w px.1 s
  have pm := rr_norm w (ah_symmetric w px xp) ks
  obtain ⟨t,bt⟩ := (an_group w).reversible.toProbeSum.total b m
  have zp := ap_add w pp (ap_linear w xp kx ks) pg bt
  obtain ⟨j,dt,_⟩ := am_total w (hs_axis w base) t
  have up := ap_linear w zp dz dt
  have pj := ro_times w (compact_positive w base) (ro_rise w pm pb (an_swap w bt)) dt
  exact ro_pos_transfer w pj (ap_unique w (ap_swap w up (ro_self w pj.1)) pu)

/-- On the ball the forward equation has a positive right hand side
    after moving the signed square and clearing the denominator. -/
theorem tangent_ball (w : rw_marked Q e o f M D P)
    (bx : rball Q e o x) (nu : ¬ SameRow Q u o)
    (h : TangentPair Q e o false x x u u a) : ro_positive Q e o a := by
  obtain ⟨d,base⟩ := hs_total w false am_unit am_unit x x
  have pd := (hs_ball w base).mp bx
  have rd := hs_axis w base
  obtain ⟨i,dd,_⟩ := am_total w rd d
  obtain ⟨j,ia,_⟩ := am_total w (am_closed w dd rd) a
  obtain ⟨b,uu,_⟩ := ap_total w u u
  have pb : ro_positive Q e o b := ⟨ro_diag w uu,fun zero => nu ((ah_anisotropic w uu).mp zero)⟩
  obtain ⟨n,db,_⟩ := am_total w rd b
  obtain ⟨s,ux,_⟩ := ap_total w u x
  obtain ⟨r,xu,_⟩ := ap_total w x u
  obtain ⟨m,sr,_⟩ := am_total w ux.1 r
  obtain ⟨t,mt⟩ := hs_sign_total w false m
  have pm := rr_norm w (ah_symmetric w ux xu) sr
  have sum := tangent_formula w base h uu ux xu sr mt dd ia db
  have nj := ro_back w sum (an_swap w mt)
  have pj := ro_rise w pm (ro_times w pd pb db) (an_swap w nj)
  have pi := ro_times w pd pd dd
  have ai := aq_comm w ia (tangent_axis w h)
  exact ⟨ro_quot w pi.1 pj.1 pi.2 ai,fun zero => pj.2 ((am_zero w ai).mpr (.inl zero))⟩

theorem tangent_positive (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (nu : ¬ SameRow Q u o) (h : TangentPair Q e o sign x x u u a) :
    ro_positive Q e o a := by
  cases sign with
  | true => exact tangent_compact w nu h
  | false => exact tangent_ball w ((hs_ball w base).mpr pd) nu h

#print axioms TangentPair
#print axioms tangent_axis
#print axioms tangent_unique
#print axioms tangent_total
#print axioms tangent_formula
#print axioms tangent_adjoint
#print axioms tangent_compact
#print axioms tangent_ball
#print axioms tangent_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
