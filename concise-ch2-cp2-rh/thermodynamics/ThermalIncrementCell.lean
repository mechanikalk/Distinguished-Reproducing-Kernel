import ThermalIncrementOrder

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

/-- The same interval on the quotient shell controls both
    endpoints. The lower increment lies strictly between the
    quadrance and curvature, and the upper one is below ai. -/
theorem thermal_increment_cell (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L y k v d c j)
    (read : hs_read Q e o true e y e o q v) (ek : ro_less Q e o e k)
    (loss : StepLoss Q e o d c Y B A F) :
    ro_positive Q e o A ∧ ro_less Q e o q F ∧ ro_less Q e o F j ∧
      ∃ a b, IntrinsicSum Q e a k ∧ ro_positive Q e o a ∧
        am_mul Q e o k q a ∧ am_mul Q e o c a j ∧
        am_mul Q e o a j b ∧ ro_less Q e o A b := by
  obtain ⟨_,U,V,_,_,single,_,sign,a,p,g,b,z,i,W,yy,ea,rv,_,su,vg,kb,kz,ba,aa,zi,rg⟩ :=
    thermal_raw_shell w k' l' two three eu sy rb row
  obtain ⟨au,fv⟩ := single A F loss
  have cell : RadialCell Q e o k q a := ⟨y,v,row.1,yy,read⟩
  obtain ⟨_,_,na,_,kq,_,_,qh,nh⟩ := thermal_cell_read w cell
  have pa : ro_positive Q e o a := ⟨na,fun ao => ro_strict w ek ((rc_add_zero w ao).mp ea)⟩
  obtain ⟨pu,pv⟩ := sign (fun yo => pa.2 ((ah_anisotropic w yy).mpr yo))
  have ra := ad_axis w aa
  obtain ⟨l,av,_⟩ := am_total w ra V
  obtain ⟨av',ul⟩ := thermal_increment_order w two three pa pv ea kb kz rv ba su rg aa zi av
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pg := ro_times w (ro_rise w pr.1 (ro_unit w) three) pu su
  have vj : ro_less Q e o V j := ⟨g,pg,vg⟩
  obtain ⟨t,aj,_⟩ := am_total w ra j
  have ut := ro_trans w ul ((ro_dilate w pa av aj).mp vj)
  obtain ⟨_,kk,kc,cj⟩ := thermal_coefficients w k' l' row
  have rc := am_closed w kk (ad_axis w kk)
  obtain ⟨m,ca,_⟩ := am_total w rc a
  have cm := ag_distrib w ea (am_one_right w rc) ca (aq_comm w kc rc)
  exact ⟨ro_pos_transfer w pu (am_rev au),
    ro_lt_rows w (thermal_le_lt w ⟨_,nh,qh⟩ av') am_refl (am_rev fv),
    ro_lt_rows w vj (am_rev fv) am_refl,a,t,ea,pa,kq,
    am_move w ca am_refl am_refl ((an_group w).cancel cm cj am_refl),
    aj,ro_lt_rows w ut (am_rev au) am_refl⟩

#print axioms thermal_increment_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
