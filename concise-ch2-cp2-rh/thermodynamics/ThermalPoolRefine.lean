import ThermalBisection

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

/-- Above the unit both endpoints of a single cell are positive. -/
theorem thermal_pool_endpoints (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (eh : ro_less Q e o e h) :
    ro_positive Q e o q ∧ ro_positive Q e o r := by
  obtain ⟨_,nq,nr,er,hq,_⟩ := thermal_cell_read w cell
  have nz : ¬ SameRow Q r o := fun eq => ro_strict w eh ((rc_add_zero w eq).mp er)
  exact ⟨⟨nq,fun eq => nz ((am_zero w hq).mpr (.inr eq))⟩,nr,nz⟩

/-- Realize a strict split using the positive square root on the same
    two tables. No choice of a partition enters the starting datum. -/
theorem thermal_pool_half (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cell : RadialCell Q e o x q r) (ex : ro_less Q e o e x) :
    ∃ h i j, RadialCell Q e o h i j ∧ am_mul Q e o h h x ∧ ro_less Q e o e h := by
  obtain ⟨h,i,j,half,hh,_⟩ := thermal_bisect_shell w k' l' cell
  obtain ⟨_,_,nj,ej,_⟩ := thermal_cell_read w half
  refine ⟨h,i,j,half,hh,j,⟨nj,?_⟩,ej⟩
  intro zero
  have eh := (rc_add_zero w zero).mp ej
  exact ro_strict w ex (am_congr w am_one_left hh eh eh)

/-- Splitting a comparison cell gives the exact correction to each
    endpoint. The two corrections on a strict split are positive. -/
theorem thermal_pool_refine (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o x q r)
    (cc : RadialCell Q e o c A B) (dd : RadialCell Q e o d C E)
    (cd : am_mul Q e o c d x) :
    ∃ l u i j, RadialBand Q e o x l u ∧ IntrinsicSum Q A C l ∧ IntrinsicSum Q B E u ∧
      am_mul Q e o A C i ∧ am_mul Q e o B E j ∧
      IntrinsicSum Q q i l ∧ IntrinsicSum Q u j r ∧
      ro_real_square Q e o i ∧ ro_real_square Q e o j ∧
      (ro_less Q e o e c → ro_less Q e o e d → ro_positive Q e o i ∧ ro_positive Q e o j) := by
  obtain ⟨a,b,i,j,l,u,prod,ac,be,al,bu,ai,uj,ni,nj⟩ := thermal_cell_product w cc dd cd
  obtain ⟨aq,br⟩ := thermal_cell_same w prod cell
  refine ⟨l,u,i,j,thermal_band_join (thermal_band_point w cc) (thermal_band_point w dd) cd al bu,
    al,bu,ac,be,(ag_rows w aq am_refl am_refl).mp ai,(ag_rows w am_refl am_refl br).mp uj,
    ni,nj,?_⟩
  intro ec ed
  obtain ⟨pa,pb⟩ := thermal_pool_endpoints w cc ec
  obtain ⟨pc,pe⟩ := thermal_pool_endpoints w dd ed
  exact ⟨ro_times w pa pc ac,ro_times w pb pe be⟩

#print axioms thermal_pool_endpoints
#print axioms thermal_pool_half
#print axioms thermal_pool_refine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
