import ThermalSeries

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Doubling the index gives H(2n) = r H(n) + s u, where
    r = R^n, s = S^n, H(n) = r Z + u and u = (r-s) B. -/
theorem thermal_gap_double (w : rw_marked Q e o f M D P)
    (rn : rpow_at Q e o R n r) (sn : rpow_at Q e o S n s)
    (sw : IntrinsicSum Q s W r) (rz : am_mul Q e o r Z z)
    (wb : am_mul Q e o W B u) (zu : IntrinsicSum Q z u H)
    (nn : IntrinsicSum Q n n k) (rh : am_mul Q e o r H a) (su : am_mul Q e o s u b)
    (ab : IntrinsicSum Q a b G) : ShellGap Q e o R S B Z k G := by
  have rr := rpow_axis w rn
  have rs := rpow_axis w sn
  obtain ⟨i,ri,_⟩ := am_total w rr r
  obtain ⟨j,sj,_⟩ := am_total w rs s
  obtain ⟨l,jl⟩ := (an_group w).reversible.onto j i
  obtain ⟨x,y,rx,sy,xy⟩ := thermal_cross w sw sw rs rr sj ri jl
  obtain ⟨c,rc,_⟩ := am_total w rr z
  obtain ⟨d,rd,_⟩ := am_total w rr u
  obtain ⟨v,db⟩ := (an_group w).reversible.toProbeSum.total d b
  have cd := ag_distrib w zu rc rd rh
  obtain ⟨v',lv,_⟩ := am_total w (az_diff_axis w (am_closed w sj rs) (am_closed w ri rr) jl) B
  have db' := ad_right w (an_group w) xy (am_compose w rx wb rd) (am_compose w sy wb su) lv
  exact ⟨i,j,l,c,v,rpow_add w rn rn nn ri,rpow_add w sn sn nn sj,jl,
    am_compose w ri rz rc,am_move w lv am_refl am_refl ((an_group w).single db' db),
    az_rotate w cd db ab⟩

/-- Both terms of H(2n) are bounded by r Z. The proof exhibits the
    unused part of 2 r Z. It requires no upper bound on B/Z. -/
theorem thermal_gap_bound (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o R) (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (na : ro_real_square Q e o A) (ah : IntrinsicSum Q A H Z)
    (gap : ShellGap Q e o R S B Z n H) (nn : IntrinsicSum Q n n k) :
    ∃ r z G h t, rpow_at Q e o R n r ∧ am_mul Q e o r Z z ∧
      ShellGap Q e o R S B Z k G ∧ IntrinsicSum Q z z t ∧
      IntrinsicSum Q G h t ∧ ro_positive Q e o h := by
  obtain ⟨r,s,W,z,u,rn,sn,sw,rz,wb,zu⟩ := gap
  have rr := rpow_axis w rn
  have pn := rpow_positive w pr rn
  have nw := (thermal_term_sign w ps sr rn sn sw).1
  have nu := ro_product w nw pb.1 wb
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,rh,_⟩ := am_total w rr H
  obtain ⟨b,su,_⟩ := am_total w (rpow_axis w sn) u
  obtain ⟨G,ab⟩ := total a b
  have next := thermal_gap_double w rn sn sw rz wb zu nn rh su ab
  obtain ⟨c,rc,_⟩ := am_total w rr z
  obtain ⟨d,rd,_⟩ := am_total w rr u
  obtain ⟨i,wi,_⟩ := am_total w (ad_axis w wb) u
  obtain ⟨j,ic⟩ := total i c
  have bi := ad_right w (an_group w) sw su wi rd
  have bj := az_rotate w bi ic (ag_distrib w (an_swap w zu) rd rc rh)
  have pj := ro_rise w (ro_product w nw nu wi) (ro_times w pn (ro_times w pn pz rz) rc) ic
  obtain ⟨l,rl,_⟩ := am_total w rr A
  have nl := ro_product w pn.1 na rl
  have al := ag_distrib w (an_swap w ah) rh rl rz
  obtain ⟨p,jl⟩ := total j l
  obtain ⟨h,lh⟩ := total l p
  obtain ⟨t,zz⟩ := total z z
  exact ⟨r,z,G,h,t,rn,rz,next,zz,raq_medial w al (az_rotate w bj jl al) ab lh zz,
    ro_rise w nl (ro_rise w nl pj (an_swap w jl)) lh⟩

#print axioms thermal_gap_double
#print axioms thermal_gap_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
