import ClosureBound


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

/-- Divide two emitted cubes by first dividing their preimages.
    The denominator is always live for a diagonal. -/
theorem cl_ratio (r : ReturnsAt K e f o) (xy : K x y d) (bb : K b b z) :
    ∃ j a, K j e a ∧ SameProbes (Links K) a z d e := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨u,⟨_,_,up⟩,ud⟩ := (ag _ _ _).mp xy
  obtain ⟨v,⟨_,_,vp⟩,vz⟩ := (ag _ _ _).mp bb
  have plus := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have ru := ((plus _ _ _).mp up).1
  have rv := ((plus _ _ _).mp vp).1
  have nv : ¬ Origin (Links K) v := by
    obtain ⟨_,_,wt⟩ := vz
    exact Temperature.live_right p ((mul _ _ _).mp wt) (Temperature.diagonal r bb).2.2
  obtain ⟨q,rq,qv,_⟩ := p.divide_right rv nv ru
  obtain ⟨l,qq⟩ := p.product rq rq
  obtain ⟨a,lq⟩ := p.product (product_axis qq) rq
  have qa : Cube (Links K) e q a := ⟨l,(mul _ _ _).mpr qq,(mul _ _ _).mpr lq⟩
  obtain ⟨j,je⟩ := pp_emit r rq qa
  have az := cube_product p ab qv qa vz ud
  have pair := line_pair p (product_axis lq) (Cycle.flip r bb bb) az
  exact ⟨j,a,je,(probe_equal p pair (p.unit_pair (product_axis az))).mpr rfl⟩

/-- All old output pairs can be tested by varying one endpoint while
    fixing the other endpoint and its diagonal, at any live anchor. -/
theorem cl_reduce (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (l : K a b u) (m : K c d v) :
    ∃ x s t, K x h s ∧ K h h t ∧ SameProbes (Links K) u v s t := by
  obtain ⟨k,z,ke,old⟩ := cl_combine r l m
  obtain ⟨t,hh⟩ := Escape.table_value r h h
  obtain ⟨j,s,je,eq⟩ := cl_ratio r ke hh
  obtain ⟨_,ej⟩ := Escape.table_value r e j
  obtain ⟨x,xh,_⟩ := cl_at r nh je ej (Release.single h)
  exact ⟨x,s,t,xh,hh,fun D dil => (old D dil).trans (eq D dil).symm⟩

/-- Necessity only reads one stored comparison per two-point state.
    The batch itself, the bound, and freshness can all be forgotten. -/
theorem cl_two (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (test : ∀ x, ∃ T y, cl_store K (fun z => z=h ∨ z=x) T y) : cl_full K := by
  rintro D dil ⟨_,_,_,_,_,_,l,m,hit⟩
  obtain ⟨x,s,t,xh,hh,old⟩ := cl_reduce r nh l m
  obtain ⟨T,y,F,get,_,_,read⟩ := test x
  obtain ⟨z,g⟩ := get s t ⟨x,h,.inr rfl,.inl rfl,xh⟩ ⟨h,h,.inl rfl,.inl rfl,hh⟩
  obtain ⟨_,_,_,_,u,v,_,_,zy,yz,same,_⟩ := read _ _ g
  exact ⟨z,y,u,v,zy,yz,(same D dil).mp ((old D dil).mp hit)⟩

theorem cl_two_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    (∀ x, ∃ T, cl_larger K (fun z => z=h ∨ z=x) T) ↔
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T := by
  refine ⟨?_,fun grow x => grow _ (Release.insert x (Release.single h)) ⟨h,.inl rfl⟩⟩
  intro test
  apply (cl_finite_iff r).mp
  apply cl_two r nh
  intro x
  obtain ⟨T,_,_,y,_,_,rows⟩ := test x
  exact ⟨T,y,rows⟩

#print axioms cl_ratio
#print axioms cl_reduce
#print axioms cl_two
#print axioms cl_two_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
