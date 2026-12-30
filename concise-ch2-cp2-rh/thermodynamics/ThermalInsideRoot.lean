import ThermalInsideEmit
import ThermalTurnRoot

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

/-- A sixth root of a pairing fits as soon as both underlying
    squared radii do. This works on the same returning collection. -/
theorem thermal_inside_root (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {V' : X → Prop} (loop : PairPass Q e o K L V' V')
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y s)
    (hr : InsideRadii Q e o V' r) (hs : InsideRadii Q e o V' s)
    (xy : ap_value Q e o x y z) (uc : am_mul Q e o u u c)
    (cz : hs_cube Q e o c z) (uu : ap_value Q e o u u n) :
    InsideRadii Q e o V' n := by
  have nonempty := hr
  obtain ⟨a,_,va,_⟩ := nonempty
  have unit := thermal_inside_count w kc loop va (count_one w)
  have pn := ro_diag w uu
  rcases ro_total w (ro_self w pn) (ro_self w (ro_unit w).1) with eq|lt|gt
  · exact thermal_inside_le w (thermal_le_same w eq) unit
  · exact thermal_inside_le w (thermal_weak lt) unit
  obtain ⟨p,hup⟩ := scalar_norm w (ad_axis w uc)
  have np := ap_unique w (norm_pair_axis w hup) uu
  obtain ⟨d,us,um⟩ := hup
  have un : NormAt Q e o u n := ⟨d,us,am_move w um am_refl am_refl np⟩
  obtain ⟨j,nc⟩ := scalar_norm w (am_closed w uc (ad_axis w uc))
  obtain ⟨h,b,zb,zh⟩ := scalar_norm w xy.1
  obtain ⟨_,rs,_⟩ := am_total w xx.1 s
  obtain ⟨g,ng,hg⟩ := (rm_cauchy w xx yy xy (ap_swap w xy zb) rs zh).1
  have hit := thermal_inside_le w ⟨g,ng,hg⟩
    (thermal_inside_product w kc loop hr hs (ro_diag w xx) rs)
  have nn := norm_mul w un un uc nc
  have nj := thermal_le_scale w pn (thermal_weak gt) (am_one_right w uu.1) nn
  have ej := thermal_le_trans w (thermal_weak gt) nj
  have pj := ro_product w pn pn nn
  obtain ⟨_,jj,jk⟩ := norm_cube w nc cz ⟨b,zb,zh⟩
  have je := am_one_right w (ad_axis w jj)
  have ek := thermal_le_trans w ej (thermal_le_scale w pj ej je jj)
  exact thermal_inside_le w (thermal_le_trans w nj (thermal_le_scale w pj ek je jk)) hit

/-- At a phase of any return, every input is already a scalar cube.
    The comparison of two such inputs is again a cube. -/
theorem thermal_pass_cube (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (loop : PairPass Q e o K L U' U') (ux : U' x) (uy : U' y)
    (xy : ap_value Q e o x y z) :
    ∃ a, hs_cube Q e o a z := by
  obtain ⟨B',_,same⟩ := thermal_pass_predecessor loop loop
  have label : ∀ j, U' j → TableLabels K L j := by
    intro j uj
    rcases (same j).mpr uj with ⟨u,v,_,_,hit⟩|⟨u,v,_,_,hit⟩
    · exact ⟨u,v,.inl hit⟩
    exact ⟨u,v,.inr hit⟩
  obtain ⟨a,ax⟩ := repeat_label w kc lp (label x ux)
  obtain ⟨b,by'⟩ := repeat_label w kc lp (label y uy)
  have ra : Aligned Q e a := by
    obtain ⟨_,aa,_⟩ := ax
    exact ad_axis w aa
  have rb : Aligned Q e b := by
    obtain ⟨_,bb,_⟩ := by'
    exact ad_axis w bb
  have rx : Aligned Q e x := by
    obtain ⟨_,aa,as'⟩ := ax
    exact am_closed w as' (am_closed w aa ra)
  obtain ⟨c,rc,bc,_,_⟩ := am_star_total w rb
  obtain ⟨d,dc,_⟩ := denominator_cube w rc
  obtain ⟨p,ac,_⟩ := am_total w ra c
  obtain ⟨_,xd,_⟩ := am_total w rx d
  have hit := hs_pair_product w (am_star_rev w (cube_adjoint w bc by' dc)) xd
  exact ⟨p,hs_cube_product w ax dc ac (am_move w xd am_refl am_refl (ap_unique w hit xy))⟩

#print axioms thermal_inside_root
#print axioms thermal_pass_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
