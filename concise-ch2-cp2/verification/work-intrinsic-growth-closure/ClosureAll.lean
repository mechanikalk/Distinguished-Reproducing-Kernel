import ClosureProbe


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

/-- Products of two emitted values, with the second conjugated, are
    themselves emitted. The representing cell agrees on every probe. -/
theorem cl_combine (r : ReturnsAt K e f o) (l : K a b x) (m : K c d y) :
    ∃ k z, K k e z ∧ SameProbes (Links K) x y z e := by
  obtain ⟨p,_,comm,ag⟩ := geometry r
  obtain ⟨t,h⟩ := Escape.table_value r d c
  obtain ⟨u,⟨_,_,au⟩,ux⟩ := (ag _ _ _).mp l
  obtain ⟨v,⟨_,_,av⟩,vt⟩ := (ag _ _ _).mp h
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨w,uv⟩ := p.product ((plus _ _ _).mp au).1 ((plus _ _ _).mp av).1
  obtain ⟨z,xt⟩ := p.product (lg_radial r.2 l) (lg_radial r.2 h)
  obtain ⟨k,ke⟩ := pp_emit r (product_axis uv) (Range.cube_pair p comm ux vt uv xt)
  have pair := line_pair p (lg_radial r.2 l) (Cycle.flip r m h) xt
  exact ⟨k,z,ke,(probe_equal p pair (p.unit_pair (product_axis xt))).mpr rfl⟩

/-- One pair represents all the probe readings of two arbitrary
    emissions. This also handles the case of no successful probe. -/
theorem cl_all (r : ReturnsAt K e f o) (h : script_sign_history K)
    (l : K a b x) (m : K c d y) :
    ∃ k s t, K k e s ∧ K e k t ∧ SameProbes (Links K) x y s t := by
  obtain ⟨j,z,je,old⟩ := cl_combine r l m
  obtain ⟨k,s,t,ke,ek,sq⟩ := pp_root r h je
  have p := r.spine
  have pair := line_pair p (lg_radial r.2 ke) (Cycle.flip r ek ke) sq
  have new := (probe_equal p (p.unit_pair (product_axis sq)) pair).mpr rfl
  exact ⟨k,s,t,ke,ek,fun D dil => (old D dil).trans (new D dil)⟩

theorem cl_iff (r : ReturnsAt K e f o) : cl_full K ↔ script_sign_history K := by
  refine ⟨cl_history r,?_⟩
  rintro h D dil ⟨_,_,_,_,_,_,l,m,old⟩
  obtain ⟨k,s,t,ke,ek,same⟩ := cl_all r h l m
  exact ⟨k,e,s,t,ke,ek,(same D dil).mp old⟩

theorem cl_growth (r : ReturnsAt K e f o) : cl_full K ↔ pp_grows K e o :=
  (cl_iff r).trans ((pp_growth_iff r).trans (pp_iff r)).symm

theorem cl_symmetric (r : ReturnsAt K e f o) : cl_full K ↔ pp_symmetric K e :=
  (cl_iff r).trans ((pp_sufficient r).trans (pp_iff r)).symm

#print axioms cl_combine
#print axioms cl_all
#print axioms cl_iff
#print axioms cl_growth
#print axioms cl_symmetric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
