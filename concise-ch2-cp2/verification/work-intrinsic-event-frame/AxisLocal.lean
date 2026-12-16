import AxisSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


/-- One intermediate point on each orbit already forces global
    subdivision with the same motion on the entire table. -/
theorem local_iff (r : ReturnsAt K e f o) :
    (∀ x y, (∃ D, Corresponds D K K ∧ Transport K D ∧ D x y) →
      ∃ M z, Corresponds M K K ∧ Transport K M ∧ M x z ∧ M z y) ↔
    (∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) := by
  constructor
  · intro loc
    refine (steps_iff r).mpr ?_
    intro c unit
    obtain ⟨g,v⟩ := rotation r unit
    obtain ⟨y,fy⟩ := g.1.1 f
    obtain ⟨M,z,h,w,fz,zy⟩ := loc f y ⟨_,g,v,fy⟩
    obtain ⟨b,hb,sub⟩ := action_factor r (bit:=false) h w
    have p := r.spine
    have gy := (rotation_mark p unit).mp fy
    have gz := (action_mark p hb false).mp (sub _ _ fz)
    obtain ⟨u,t,eq,ub,gt⟩ := acts_product p gz (sub _ _ zy)
    change b=u at eq
    obtain rfl := eq
    obtain rfl := (p.incidence.coords p.moves gy gt (fun _ => Iff.rfl)).2
    exact ⟨_,hb,ub⟩
  rintro steps x y ⟨D,g,v,xy⟩
  obtain ⟨M,h,t,all⟩ := steps D g v
  obtain ⟨z,xz,zy⟩ := all x y xy
  exact ⟨M,z,h,t,xz,zy⟩

/-- No generator is supplied. The comparison symmetries supply a
    direction, after which the limit tests apply in that direction. -/
theorem script_iff (r : ReturnsAt K e f o) :
    let Q := FlagPlane (Links K) e f
    let a := east r.spine
    Repeat.Law K e f o ↔
    (∀ x y, (∃ D, Corresponds D K K ∧ Transport K D ∧ D x y) →
      ∃ M z, Corresponds M K K ∧ Transport K M ∧ M x z ∧ M z y) ∧
    ∀ j, Generator Q a j → Flow.GraphClosed Q a j ∧
      ∀ x y, Radial Q a x → Radial Q a y → Q x y →
        (∃ U, Flow.At Q a j U x) ∨ (∃ U, Flow.At Q a j U y) := by
  intro Q a
  constructor
  · intro p
    exact ⟨(local_iff r).mpr (script_steps p),fun _ gj => ⟨(flag_graph p gj).2,flag_coverage p gj⟩⟩
  rintro ⟨loc,all⟩
  obtain ⟨i,j,star,ij⟩ := star_from_steps r ((local_iff r).mp loc)
  have d := r.source.diagonal.tests
  obtain ⟨k,rfl⟩ := (flag_lift r.spine).onto i
  have g := (flag_generator_iff d (flag_tests d) k).mpr ((generator_edge d).mpr ⟨j,star,ij⟩)
  exact (flag_iff r).mpr ⟨k,g,all k g⟩

#print axioms local_iff
#print axioms script_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
