import RHRadiusMargin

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

/-- Normalized trace bound for every finite path, including the initial case.
    For any positive j with N(d)+j ≤ γ we have (1+D)j ≤ N(τ). -/
theorem radius_bound (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ) (dd : am_mul Q e o d d z)
    (dn : NormAt Q e o d n) (path : PathTrace Q e o S K L z x t)
    (nl : NormAt Q e o x l) (el : IntrinsicSum Q e l k) (tt : NormAt Q e o t h)
    (pj : ro_positive Q e o j) (nj : IntrinsicSum Q n j p) (ps : IntrinsicSum Q p s γ)
    (hs : ro_real_square Q e o s) (kj : am_mul Q e o k j q) :
    ¬ ro_less Q e o h q := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have pk := ro_rise w (ro_diag w (norm_pair_axis w nl)) (ro_unit w) (an_swap w el)
  have rb := ad_axis w scale.2.2.1
  have pc := scale.2.2.2.2.2.2
  obtain ⟨ω,zc⟩ := total z γ
  obtain ⟨Z,bt,_⟩ := am_total w rb ω
  have rz := am_closed w bt (an_sum_axis w (am_closed w dd (ad_axis w dd))
    (am_star_axis w (ro_self w pc.1)) zc)
  obtain ⟨T,βt,_⟩ := am_total w rb t
  obtain ⟨u,H,v,g,col,diag⟩ := path
  rcases radius_pair w hi eq k' l' scale zc bt rz βt col diag with
    ⟨xe,_,_,_,_,et⟩|⟨l',k0,b,m,r,a,c,nl',_,_,ek,tv,vv,zm,ep,lf,hf⟩
  · subst x
    have le' := norm_unique w nl ⟨e,am_star_one,am_one_left⟩
    have kt := group.single ((ag_rows w am_refl le' am_refl).mp el) et
    obtain ⟨_,tu,th⟩ := tt
    have ut := am_star_congr w tu (ap_star_add w am_star_one am_star_one et et) am_refl
    have km := am_move w th (am_rev kt) (am_trans ut (group.single et scale.1)) am_refl
    obtain ⟨A,ns⟩ := total n s
    obtain ⟨B,pB,cb⟩ := radius_two w scale
    obtain ⟨C,ab⟩ := total A B
    have pa := ro_add w (ro_diag w (norm_pair_axis w dn)) hs ns
    have jc := az_rotate w (az_rotate w (an_swap w nj) ns ps) ab cb
    exact gap_exclude w pk.1 (ro_add w pa pB.1 ab) jc kj km ro_zero
      (group.reversible.toProbeSum.zero (ra_origin w) h).2
  obtain ⟨J,jj⟩ := total j j
  obtain ⟨Y,R,U,zy,zr,pu,ju⟩ := radius_margin w scale dd dn zc bt pj hs nj ps jj
  have pr := ro_add w (ro_add w pj.1 pj.1 jj) pu ju
  obtain ⟨E,kr,_⟩ := am_total w (ad_axis w kj) R
  obtain ⟨W,nt⟩ := scalar_norm w (am_closed w βt (gap_axes w col diag).2.2)
  have bn : NormAt Q e o β μ := ⟨β,ro_self w scale.2.2.2.2.2.1.1,scale.2.2.1⟩
  have hh := (ri_double w scale.1).mp (norm_mul w bn tt βt nt)
  have kk := group.single ((ag_rows w am_refl (norm_unique w nl' nl) am_refl).mp ek) el
  obtain ⟨D',pd,ed⟩ := radius_cancel w pk (gap_axes w col diag).2.1 zy zr pr tv vv zm
    ((ag_rows w kk am_refl am_refl).mp ep) lf hf nt kr
  obtain ⟨B,qq⟩ := total q q
  obtain ⟨_,kJ,_⟩ := am_total w (ad_axis w kj) J
  have kb := am_move w kJ am_refl am_refl (group.single (ag_distrib w jj kj kj kJ) qq)
  rintro ⟨V,pv,hv⟩
  obtain ⟨A,va⟩ := total V V
  exact gap_exclude w pk.1 pu ju kb kr pd ed ⟨A,ro_rise w pv.1 pv va,raq_medial w hv hv hh va qq⟩

#print axioms radius_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
