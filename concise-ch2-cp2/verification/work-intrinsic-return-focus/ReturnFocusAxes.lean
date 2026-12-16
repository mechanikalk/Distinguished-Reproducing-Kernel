import ReturnResidualSolution
import ReturnResidualModels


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

/-- Orbit coverage on the marked axis transports to every live
    axis. Zero is recognized before the move is pulled back. -/
theorem fc_access (s : Equivalent Q (Links K)) (ho : Origin (Links K) o)
    (ax : AxisOrbit K e o) (rot : Orient K e) (ne : ¬ Origin (Links K) e)
    (nx : ¬ Origin (Links K) x) (r : Radial Q x t) :
    t=o ∨ ∃ M N, sc_pair Q M N ∧ M x t := by
  obtain ⟨b,⟨D,d,xb⟩,eb⟩ := rot x
  obtain ⟨y,ty⟩ := d.1 t
  have g := Transport.links d
  have pb := sc_at ho ax (fun z => nx ((g.origin xb).mpr z)) eb
  have by' := four_aligned g xb ty
    (show Aligned (Links K) x t from ⟨t,(s.radial _ _).mp r,fun _ => Iff.rfl⟩)
  have ey : Aligned (Links K) e y := by
    obtain ⟨_,_,m,v⟩ := id pb
    exact total_on_axis m v by'
  cases ax.1 y ey with
  | inl z =>
    have ot := (g.origin ty).mpr (z.symm ▸ ho)
    have et : Aligned (Links K) e t :=
      ⟨t,.inr (fun ⟨w,_,tw⟩ => ot w tw),fun _ => Iff.rfl⟩
    refine .inl ((ax.1 t et).resolve_right ?_)
    rintro ⟨M,N,m,mt⟩
    exact ne ((s.origin _).mp ((sc_origin (sc_pair_of s m) mt).mpr ((s.origin _).mpr ot)))
  | inr py =>
    obtain ⟨M,N,m,mt⟩ := total_orbit_transfer d xb ty pb py
    exact .inr ⟨M,N,sc_pair_of s m,mt⟩

/-- A transverse axis and the marked axis jointly separate incidence
    rows. Each nonzero radial probe is an actual paired-motion image. -/
theorem fc_axes (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ f, (∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y) ∧
      (∀ t, Radial Q e t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M e t) ∧
      (∀ t, Radial Q f t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M f t) := by
  obtain ⟨r,rep⟩ := ir_shorten g c
  obtain ⟨sym,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_axis sym s zero ne rep
  have rot := sc_position s turn
  have step := sc_step sym zero sh rot ax
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have reach := sc_reach sym zero ne step r s ax (sc_orient s rot) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have live : ¬ Origin (Links A) e := fun z => ne ((s.origin _).mpr z)
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho live ax h oe ao ((s _ _).mp ae) cover
  have proj := sx_project ho ax h oe pt et cover
  have base : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,ru,hx⟩ := proj x
    exact sx_address ru hx
  have sep := sx_distinguish base ho live ax rot (sx_detect ho live ax pt et rot cover)
  have orient := sc_orient s rot
  refine ⟨f,?_,fun _ => fc_access s ho ax orient live live,
    fun _ => fc_access s ho ax orient live (fun z => nf ((s.origin _).mpr z))⟩
  intro x y u v z
  have eq := sep x y ((s.same _ _ _).mp u) ((s.same _ _ _).mp v)
  exact (s _ _).trans ((eq z).trans (s _ _).symm)

#print axioms fc_access
#print axioms fc_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
