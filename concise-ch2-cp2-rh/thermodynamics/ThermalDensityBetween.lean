import ThermalDensityOrder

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

/-- Insert an actual measured shell between a density and any
    competing nonnegative value. Bisect d+a twice, obtaining a shell
    H with H⁴=d+a. Its cubic E accounts for the strict difference.
    Neither an Archimedean property nor a continuity rule is used. -/
theorem thermal_density_between (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j)
    (hj : am_mul Q e o h j R) (na : ro_real_square Q e o a) :
    ∃ y H T E C J S b, ShellRow Q e o K L y H T E C J ∧ am_mul Q e o H J S ∧
      IntrinsicSum Q d a b ∧ IntrinsicSum Q E S b ∧ am_mul Q e o C C b ∧
      (ro_less Q e o R a → ro_less Q e o h H ∧ ro_less Q e o S a) ∧
      (ro_less Q e o a R → ro_less Q e o H h ∧ ro_less Q e o a S) := by
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨p,rd⟩ := row.2.1
  obtain ⟨_,_,_,_,_,_,v,cc,_,dr,_⟩ := thermal_density_facts w k' l' row rd hj
  obtain ⟨b,da⟩ := (an_group w).reversible.toProbeSum.total d a
  obtain ⟨g,ng,eg⟩ := thermal_density_unit w row.1 hh hc
  obtain ⟨k,ga⟩ := (an_group w).reversible.toProbeSum.total g a
  have base := (shell_compact_range w).mpr ⟨k,az_rotate w eg ga da,ro_add w ng na ga⟩
  obtain ⟨_,_,cell⟩ := thermal_cell_exists w base
  obtain ⟨l,_,_,mid,ll,_⟩ := thermal_bisect_shell w k' l' cell
  obtain ⟨H,_,_,⟨y,_,hy,_⟩,hl,_⟩ := thermal_bisect_shell w k' l' mid
  obtain ⟨T,E,C,J,other⟩ := thermal_density_row w k' l' hy
  obtain ⟨_,HH,HC,_⟩ := thermal_coefficients w k' l' other
  obtain ⟨S,HJ,_⟩ := am_total w (ad_axis w HH) J
  obtain ⟨q,read⟩ := other.2.1
  obtain ⟨_,_,_,_,_,_,z,sq,_,add,_⟩ := thermal_density_facts w k' l' other read HJ
  have cl := am_congr w HH hl am_refl am_refl
  have zb := am_congr w sq ll cl cl
  have CC := am_move w sq am_refl am_refl zb
  have es := (ag_rows w am_refl am_refl zb).mp add
  have ph := compact_positive w row.1
  have pH := compact_positive w hy
  refine ⟨y,H,T,E,C,J,S,b,other,HJ,da,es,CC,?_,?_⟩
  · intro ra
    obtain ⟨lt,u,pu,du⟩ := thermal_fourth_order w ph pH hh HH hc HC cc CC
      ((thermal_translate w dr da).mp ra)
    exact ⟨lt,u,pu,az_difference w es da du⟩
  intro ar
  obtain ⟨lt,u,pu,eu⟩ := thermal_fourth_order w pH ph HH hh HC hc CC cc
    ((thermal_translate w da dr).mp ar)
  exact ⟨lt,u,pu,az_difference w da es eu⟩

#print axioms thermal_density_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
