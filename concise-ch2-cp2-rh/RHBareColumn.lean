import RHBareProduct
import RHChartArea

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


theorem bare_tilt (w : rw_marked Q e o f M D P) (loop : Q e e) :
    (∃ a, ContactProduct Q u y x a ∧ IntrinsicSum Q u a b) ↔
      Tilt Q e o true x y u b := by
  constructor
  · rintro ⟨a,h,sum⟩
    obtain ⟨r,ur,_⟩ := ap_total w u y
    exact ⟨r,a,⟨r,ur,am_refl⟩,(bare_product w loop ur).mp h,sum⟩
  rintro ⟨r,a,⟨i,ui,ir⟩,rx,sum⟩
  exact ⟨a,(bare_product w loop ui).mpr (am_move w rx (am_rev ir) am_refl am_refl),sum⟩

theorem bare_shift (w : rw_marked Q e o f M D P) (loop : Q e e)
    (base : hs_pair Q e o true e x e y d) :
    (∃ c, ContactProduct Q x y b c ∧ IntrinsicSum Q b c v) ↔
      am_mul Q e o d b v := by
  obtain ⟨r,a,xr,ra,ea⟩ := (hs_affine w).mp base
  have xa := ap_compat w xr am_refl am_refl ra
  constructor
  · rintro ⟨c,h,sum⟩
    obtain ⟨t,dt,_⟩ := am_total w (hs_axis w base) b
    have bt := ad_right w (an_group w) ea am_one_left ((bare_product w loop xa).mp h) dt
    exact am_move w dt am_refl am_refl ((an_group w).single bt sum)
  intro dv
  obtain ⟨c,ac,_⟩ := am_total w xa.1 b
  exact ⟨c,(bare_product w loop xa).mpr ac,ad_right w (an_group w) ea am_one_left ac dv⟩

/-- The contact operation gives the entire backward chart,
    including every name of the answer at a singular cell. -/
theorem bare_column (w : rw_marked Q e o f M D P) (loop : Q e e) :
    ContactColumn Q x y u v ↔ ChartBack Q e o true x y u v := by
  constructor
  · rintro ⟨a,b,c,ua,sum,bc,out⟩
    obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
    exact ⟨d,b,base,(bare_tilt w loop).mp ⟨a,ua,sum⟩,(bare_shift w loop base).mp ⟨c,bc,out⟩⟩
  rintro ⟨d,b,base,tilt,dv⟩
  obtain ⟨a,ua,sum⟩ := (bare_tilt w loop).mpr tilt
  obtain ⟨c,bc,out⟩ := (bare_shift w loop base).mpr dv
  exact ⟨a,b,c,ua,sum,bc,out⟩

#print axioms bare_tilt
#print axioms bare_shift
#print axioms bare_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
