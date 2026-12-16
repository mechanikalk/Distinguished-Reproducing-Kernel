import ReturnGrowDilateAxis
import ReturnGrowDilateUnit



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

variable {U V : X → X → Prop}

/-- The two components act on opposite ends of the displacement,
    transporting its contact alternative to the new mark. -/
theorem gr_dilate_shift (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    ex_shift Q a o (Chain (Reverse V) (Chain M U)) := by
  have step := ex_shift_of h.2.1
  have v := sc_swap h.1 d
  have live := ex_live_e h.1 step
  obtain ⟨z,_,_,ne,_⟩ := ex_projections h
  have s := sx_graph h.1 z live
  have up := parallel_under s.reverse (sc_link h.1 s d).parallel
  have vp := parallel_under s.reverse (sc_link h.1 s v).parallel
  refine ⟨chain_parallel (parallel_reverse vp) (chain_parallel step.1 up),
    ⟨o,(show V o o from gr_dilate_zero h v),e,step.2.1,ea⟩,?_⟩
  rintro x y ⟨t,tx,u,tu,uy⟩
  change V t x at tx
  rcases step.2.2 _ _ tu with hit|⟨j,rj,hj⟩
  · exact .inl ((v.2.2 tx ea).mp hit)
  obtain ⟨k,jk⟩ := v.1.1 j
  have rk := ge_aligned live ne h.2.2.1 ((v.1.2.2 jk e).mp ⟨j,rj,fun _ => Iff.rfl⟩)
  exact .inr ⟨_,(gr_dilate_ray h d ea k).mpr rk,(d.2.2 uy jk).mp hj⟩

/-- A live radial change of scale preserves crosses and the turns
    into alignment. These constraints cannot detect a dilation. -/
theorem gr_dilate_change (h : ex_joint Q e o M)
    (d : sc_pair Q U V) (ea : U e a) :
    a≠o ∧ ge_axis Q a o ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D) := by
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  obtain ⟨g,c⟩ := ex_reconstruct h
  obtain ⟨z,clas,_,neq,_,j,_,je⟩ := ex_projections h
  have ne : a≠o := fun eq => live ((sc_origin d ea).mpr (eq.symm ▸ z))
  obtain ⟨t,at'⟩ := ((clas a).2).resolve_left ne
  refine ⟨ne,?_,?_⟩
  · intro b rb
    rcases gr_dilate_walk h d ea rb with eq|⟨H,J,S,m,w⟩
    · exact .inl eq
    refine .inr ⟨H,J,S,m,ge_pair_cross at' ?_ m,w⟩
    intro A B C D i l x y u v ai al lx iy
    have cross := ge_pair_cross (h.1 _ _ je) (ge_prior h.1 z live (rb_local_of g c)) u
    exact ge_commute h.1 live neq h.2.2.1 u cross v
      (show Chain C A a x from ⟨l,al,lx⟩) ⟨i,ai,iy⟩
  intro x
  obtain ⟨y,D,z,xy,ey⟩ := ge_turns h.1 live neq h.2.2.1 h.2.2.2 x
  have ay := total_aligned_flip ((d.1.2.2 ea y).mp (total_aligned_flip ey))
  exact ⟨y,D,⟨z.1,z.2.1,z.2.2.1⟩,xy,ay,ge_diag at' z⟩

#print axioms gr_dilate_shift
#print axioms gr_dilate_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
