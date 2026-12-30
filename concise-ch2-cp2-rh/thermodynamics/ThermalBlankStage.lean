import ThermalBlankClass
import ThermalRetainedContact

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

/-- At any positive count, exactly one compact quadrance has one
    distinguishable blank row. The test quantifies over all points,
    without choosing a representative of each row. -/
theorem thermal_blank_stage (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V') :
    ∃ d m u p x t, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      RadiusPeak Q e o V' d m ∧ am_mul Q e o m p e ∧
      NearestContact Q e o V' u p ∧ RadialCell Q e o x t p ∧
      BlankOn Q e o L V' t u ∧
      (∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
      ∀ h q a, RadialCell Q e o h q a →
        ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
        (SplitBlank Q e o L V' q ↔ ro_less Q e o t q) := by
  obtain ⟨y,d,m,u,p,cm,nm,_,kd,top,_,_,_,_,du,uu,mp,_,_,blank,near,only,_⟩ :=
    thermal_retained_contact w ee k' l' nz run
  obtain ⟨d',kd',pd'⟩ := (compact_entries w k').2.2 y
  have pd := ro_pos_transfer w pd' ((compact_entries w k').2.1 y y d' d kd' kd)
  have au := ro_self w (inverse_positive w pd du).1
  obtain ⟨x,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨t,j,read⟩ := radial_exists (x:=u) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  have first : RadialCell Q e o x t p :=
    ⟨u,j,(shell_equations (m:=o) w near.2.1).1.mpr ep,near.2.1,read⟩
  have test := (thermal_contact_cell w ee k' l').2
  have classify := fun {h q a} (cell : RadialCell Q e o h q a) =>
    thermal_blank_class w ee (fun b c => (test b c).1) two top.1 du au uu near only first cell
  refine ⟨d,m,u,p,x,t,cm,nm,top,mp,near,first,⟨⟨j,read⟩,d,top.1,blank⟩,?_,
    fun _ _ _ cell => ⟨(classify cell).1,(classify cell).2.2⟩⟩
  intro q
  constructor
  · intro one
    obtain ⟨z,⟨⟨b,zb⟩,hit⟩,rest⟩ := one
    obtain ⟨a,zz,_⟩ := ap_total w z z
    obtain ⟨h,ea⟩ := (an_group w).reversible.toProbeSum.total e a
    have cell : RadialCell Q e o h q a :=
      ⟨z,b,(shell_equations (m:=o) w zz).1.mpr ea,zz,zb⟩
    exact (classify cell).2.1.mp ⟨z,⟨⟨b,zb⟩,hit⟩,rest⟩
  intro qt
  obtain ⟨_,_,v,xv,tv⟩ := (thermal_cell_iff w).mp first
  have cell : RadialCell Q e o x q p := (thermal_cell_iff w).mpr
    ⟨ep,ro_diag w near.2.1,v,xv,(ag_rows w qt am_refl am_refl).mpr tv⟩
  exact (classify cell).2.1.mpr qt

#print axioms thermal_blank_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
