import DualChartSixth
import DualChartProbeMap


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Scalar reconstruction from two diagonal readings and a mixed triple. -/
def dc_decode (Q : X → X → Prop) (e d i j k l z : X) :=
  ∃ a b h t c w, dc_sixth Q e d a ∧ dc_sixth Q e i b ∧ dc_reading Q e j k l h ∧
    Projective.times Q e a b t ∧ Projective.times Q e t h c ∧
    Projective.plus Q e e c w ∧ Cube Q e w z

theorem dc_decode_iff (r : ReturnsAt K e f o) (g : dc_map (Links K) e x u)
    (m : dc_map (Links K) e y v) (du : Dual (Links K) e false u u d)
    (dv : Dual (Links K) e false v v i) (pr : dc_probe (Links K) e u v j k l) :
    K x y z ↔ dc_decode (Links K) e d i j k l z := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  have mul := p.incidence.projective_times p.moves
  have da (z : X) := dc_label (a:=z) r g du
  have db (z : X) := dc_label (a:=z) r m dv
  obtain ⟨a,ra,sx⟩ := g
  obtain ⟨b,rb,sy⟩ := m
  have fb := norm_square_fixed p (dc_root_live r rb).1
  apply (ag _ _ _).trans
  constructor
  · rintro ⟨w,⟨c,xy,add⟩,cube⟩
    obtain ⟨h,_,uv,_⟩ := pair_value p u v
    obtain ⟨t,atb⟩ := p.product sx.1 sy.1
    obtain ⟨_,th⟩ := p.product (product_axis atb) uv.1
    obtain rfl := pair_unique p xy (dc_gram p ab sx sy fb uv atb th)
    exact ⟨a,b,h,t,c,w,(da _).mpr ra,(db _).mpr rb,(dc_read r pr).mp uv,
      (mul _ _ _).mpr atb,(mul _ _ _).mpr th,add,cube⟩
  rintro ⟨a',b',h,t,c,w,ha,hb,read,atb,th,add,cube⟩
  obtain rfl := dc_root_unique r ra ((da _).mp ha)
  obtain rfl := dc_root_unique r rb ((db _).mp hb)
  have xy := dc_gram p ab sx sy fb ((dc_read r pr).mpr read)
    ((mul _ _ _).mp atb) ((mul _ _ _).mp th)
  exact ⟨w,⟨c,xy,add⟩,cube⟩

#print axioms dc_decode
#print axioms dc_decode_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
