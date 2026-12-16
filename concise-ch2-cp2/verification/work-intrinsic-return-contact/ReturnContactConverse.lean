import ReturnContactPath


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

/-- Every local target can actually be reached by the same two-step
    schedule, with the full frame rule. -/
theorem ct_local (g : ir_base Q e o) (c : sc_cycle Q e o) : ct_paths Q e o := by
  have ne := sc_live g.1 g.2.2.1
  have zero := g.2.1
  have loc := rb_local_of g c
  have pin : DistinctAxis Q e := ir_distinct g (ir_shorten g c).2
  obtain ⟨_,_,_,_,xe,_⟩ := (rb_conditions g c).2.1
  intro a ra
  rcases rb_shift_partner ne loc ra with eq|⟨M,N,m,ea⟩
  · exact .inl eq
  obtain ⟨U,V,D,z,b,u,d,ez,bz,ba⟩ := ex_axis zero ne (ex_replay g c) m ea
  refine .inr ⟨U,V,D,_,_,z,b,u,d,sc_twice Q e,ez,bz,ba,
    (ir_angular g c a).mpr (m.1.aligned ea),?_,?_⟩
  · intro x sx
    have xa := (m.1.2.2 ea x).mp (total_aligned_flip ((ir_angular g c x).mp sx))
    obtain ⟨t,rt,row⟩ := total_aligned_flip xa
    rcases rt with rfl|miss
    · exact .inl (pin ra (fun z => (row z).symm)).symm
    exact .inr fun ⟨w,aw,xw⟩ => miss ⟨w,aw,(row w).mpr xw⟩
  exact ge_pair_cross (g.1 _ _ xe) (ge_prior g.1 zero ne loc) (ex_chain g.1 u (sc_join d d))

#print axioms ct_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
