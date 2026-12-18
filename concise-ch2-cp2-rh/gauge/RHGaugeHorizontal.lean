import RHGaugeTransfer
import RHGaugeHamiltonSplit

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- Pair the horizontal part with a second displacement. Its mixed
    value is the signed metric multiplied by the diagonal. -/
theorem gauge_horizontal (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (drop : hs_drop Q e o sign o u e x q a b c z)
    (gu : TangentPair Q e o sign x x u j r) (rs : hs_sign Q o sign r s)
    (ds : am_mul Q e o d s y) : hs_form Q e o sign (c,z) (o,j) y := by
  have hq := gauge_projection w base pd drop
  obtain ⟨qe,qx,ac,bz,perp⟩ := drop
  obtain ⟨h,sj⟩ := hs_total w sign am_unit (am_null w) x j
  obtain ⟨t,uj⟩ := hs_total w sign (am_null w) (am_null w) u j
  obtain ⟨l,qh,_⟩ := am_total w (ad_axis w qe) h
  have yl := gauge_hamilton_probe w base hq gu rs sj uj ds qh
  obtain ⟨m,hj⟩ := hs_total w sign (hs_args w perp).1 (am_null w) z j
  obtain ⟨p,lm⟩ := (an_group w).reversible.toProbeSum.total l m
  have pt := hs_unique w (hs_add w (hs_first w sj qe qx qh) hj ac bz lm) uj
  have my := (an_group w).cancel lm (an_swap w yl) pt
  obtain ⟨e',u',v',t',adj,prod,probe,sgn,add⟩ := hj
  exact ⟨e',u',v',t',adj,prod,probe,sgn,(ag_rows w am_refl am_refl my).mp add⟩

/-- The vertical part of the second displacement drops out.
    The other two factors give exactly the squared chart magnitude. -/
theorem gauge_cross (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R)
    (move : R A H) (jh : hs_smul Q e o j B H)
    (perp : hs_form Q e o sign B (e,y) o)
    (step : GaugeStep Q e o R y j u v k) (norm : NormAt Q e o j n)
    (hv : hs_form Q e o sign B (o,v) r) (hu : hs_form Q e o sign A (o,u) t) :
    am_mul Q e o n r t := by
  obtain ⟨U,V,W,hit,vert,tan,vw,vw'⟩ := gauge_components w step
  obtain ⟨m,jm,norm⟩ := norm
  obtain ⟨l,_,kl,_⟩ := am_star_total w (ad_axis w vert.1)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have hy := hs_first w perp jh.1 jh.2 (am_zero_right w (ad_axis w jh.1))
  have hv' := hs_second w hy kl vert.1 vert.2 (am_zero_right w (am_star_axis w (am_star_rev w kl)))
  obtain ⟨p,np,pair⟩ := gram_factor (A₃:=(o,v)) w hv jh tan jm norm
  have sum := hs_add_right (T:=H) (U:=V) (V:=W) (W:=U) w hv' pair vw vw' (zero p).1
  exact am_move w np am_refl am_refl (hs_unique w sum ((law move hit t).mp hu))

#print axioms gauge_horizontal
#print axioms gauge_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
