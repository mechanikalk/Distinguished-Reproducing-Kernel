import ThermalTransport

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

/-- Record a pair of actual radial measurements at the two
    quadrances supplied by the channels. A and G are the sum and
    product of the two squared radii. N uses the form diagonals. -/
def ModeGeometry (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s T x W p q A G N : X) : Prop :=
  ∃ a b g t u y z d c j D C J, am_mul Q e o r T a ∧
    am_mul Q e o r a g ∧ am_mul Q e o s b g ∧
    ShellRow Q e o K L y x t d c j ∧ ap_value Q e o y y p ∧ hs_read Q e o true e y e o a t ∧
    ShellRow Q e o K L z W u D C J ∧ ap_value Q e o z z q ∧ hs_read Q e o true e z e o b u ∧
    IntrinsicSum Q p q A ∧ am_mul Q e o p q G ∧ am_mul Q e o x W N

/-- The origin realizes the unit values of both form diagonals
    and zero radii. No finite positive count ratio is asserted. -/
theorem thermal_origin_pair (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) :
    ModeGeometry Q e o K L r s o e e o o o o e := by
  obtain ⟨row,_⟩ := thermal_identity w k' l'
  have eq : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have read := (zonal_coordinate (sign:=true) w (ap_zero w o) am_refl eq).mpr
    ⟨am_one_live w,an_swap w eq,am_one_left,am_one_left⟩
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have rz := am_zero_right w (am_star_axis w (ro_self w pr.1))
  have sz := am_zero_right w (am_star_axis w (ro_self w ps.1))
  exact ⟨o,o,o,e,e,o,o,e,e,o,e,e,o,rz,rz,sz,row,ap_zero w o,read,row,ap_zero w o,read,
    (rc_add_zero w am_refl).mpr am_refl,am_zero_right w (am_null w),am_one_left⟩

/-- Read the multipliers, their inverses and their product shell
    using only the two measured points. -/
theorem thermal_geometry_read (w : rw_marked Q e o f M D P)
    (pair : ModeGeometry Q e o K L r s T x W p q A G N) :
    IntrinsicSum Q e p x ∧ IntrinsicSum Q e q W ∧
    IntrinsicSum Q p q A ∧ am_mul Q e o p q G ∧ am_mul Q e o x W N ∧
    ro_positive Q e o x ∧ ro_positive Q e o W ∧ ro_positive Q e o N ∧
    (∃ y, hs_pair Q e o true e y e y N) ∧
    ∃ a b g t u, am_mul Q e o r T a ∧ am_mul Q e o r a g ∧ am_mul Q e o s b g ∧
      IntrinsicSum Q a t e ∧ am_mul Q e o x t e ∧ am_mul Q e o x a p ∧
      IntrinsicSum Q b u e ∧ am_mul Q e o W u e ∧ am_mul Q e o W b q := by
  obtain ⟨a,b,g,t,u,y,z,d,c,j,D',C,J,rt,ra,sb,ry,yp,at',rz,zq,bu,pq,pg,prod⟩ := pair
  have ex := (shell_equations (m:=o) w yp).1.mp ry.1
  have ew := (shell_equations (m:=o) w zq).1.mp rz.1
  have px := compact_positive w ry.1
  have pw := compact_positive w rz.1
  obtain ⟨_,ae,xt,xa⟩ := (zonal_coordinate (sign:=true) w yp am_refl ex).mp at'
  obtain ⟨_,be,wu,wb⟩ := (zonal_coordinate (sign:=true) w zq am_refl ew).mp bu
  exact ⟨ex,ew,pq,pg,prod,px,pw,ro_times w px pw prod,thermal_realize w ry.1 rz.1 prod,
    a,b,g,t,u,rt,ra,sb,ae,xt,xa,be,wu,wb⟩

#print axioms ModeGeometry
#print axioms thermal_origin_pair
#print axioms thermal_geometry_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
