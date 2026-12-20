import ThermalBandCut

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

/-- Difference of squares on the recovered axis, including
    signed differences. -/
theorem thermal_square_change (w : rw_marked Q e o f M D P)
    (px : ro_real_square Q e o x) (py : ro_real_square Q e o y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (xy : IntrinsicSum Q x y s) (xd : IntrinsicSum Q x d y)
    (ag : IntrinsicSum Q a g b) : am_mul Q e o s d g := by
  obtain ⟨t,xt,_⟩ := am_total w (ad_axis w xx) y
  obtain ⟨p,xp,_⟩ := am_total w (ad_axis w xx) d
  obtain ⟨q,yq,_⟩ := am_total w (ad_axis w yy) d
  obtain ⟨v,sv,_⟩ := am_total w (am_star_axis w (ro_self w (ro_add w px py xy))) d
  have ap := ag_distrib w xd xx xp xt
  have tq := ag_distrib w xd (aq_comm w xt (ad_axis w yy)) yq yy
  have av := az_rotate w ap (ad_right w (an_group w) xy xp yq sv) tq
  exact am_move w sv am_refl am_refl ((an_group w).cancel av ag am_refl)

/-- The positive square root of a measured diagonal is itself
    a measured diagonal. Its reciprocal is supplied by the
    original normalized amplitude. -/
theorem thermal_bisect_shell (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cell : RadialCell Q e o H A R) :
    ∃ h q r, RadialCell Q e o h q r ∧ am_mul Q e o h h H ∧
      ∀ v, ro_positive Q e o v → am_mul Q e o v v H → SameRow Q v h := by
  obtain ⟨pH,_,nR,eR,_⟩ := thermal_cell_read w cell
  obtain ⟨x,_,hx,_⟩ := cell
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨_,t,c,j,row,_⟩ := thermal_probe w k' l' kd
  obtain ⟨p,px⟩ := (thermal_amplitude w k' kd).1
  obtain ⟨u,pu,_,uu,_⟩ := thermal_root w k' l' row px
  have ht := am_move w (thermal_coefficients w k' l' row).1 (hs_unique w row.1 hx) am_refl am_refl
  obtain ⟨h,hu,_⟩ := am_total w (ad_axis w ht) u
  have ph := ro_times w pH pu hu
  have he := am_compose w hu uu ht
  have hh := raq_cross w hu he (am_one_right w (ad_axis w ht))
  obtain ⟨s,es⟩ := (an_group w).reversible.toProbeSum.total e h
  obtain ⟨r,er⟩ := (an_group w).reversible.onto e h
  have sr := thermal_square_change w (ro_unit w).1 ph.1 am_one_left hh es er eR
  have ps := ro_rise w (ro_unit w).1 ph es
  have nr := ro_quot w ps.1 nR ps.2 (aq_comm w sr (az_diff_axis w am_unit (ad_axis w hh) er))
  obtain ⟨q,qt⟩ := (an_group w).reversible.onto u e
  refine ⟨h,q,r,(thermal_cell_iff w).mpr ⟨er,nr,u,he,an_swap w qt⟩,hh,?_⟩
  intro v pv vv
  obtain ⟨l,vl⟩ := (an_group w).reversible.onto v h
  obtain ⟨m,vm⟩ := (an_group w).reversible.toProbeSum.total v h
  have ml := thermal_square_change w pv.1 ph.1 vv hh vm vl
    ((rc_add_zero w am_refl).mpr am_refl)
  have nm := (ro_rise w pv.1 ph vm).2
  exact (rc_add_zero w (((am_zero w ml).mp am_refl).resolve_left nm)).mp vl

#print axioms thermal_square_change
#print axioms thermal_bisect_shell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
