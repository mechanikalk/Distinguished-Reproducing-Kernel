import ClosureEntry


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

/-- Return moves preserve every dilation reading, including at
    comparisons for which a specific probe misses at both ends. -/
theorem st_transport (r : ReturnsAt K e f o) (cpl : Coupled K D)
    (ax : D a x) (by' : D b y) : SameProbes (Links K) a b x y := by
  intro U dil
  constructor
  · intro hit
    obtain ⟨M,N,m,test⟩ := cl_linked r dil hit
    exact (test x y).mp ((cpl.2.2 ax by' M N m).mp ((test a b).mpr hit))
  · intro hit
    obtain ⟨M,N,m,test⟩ := cl_linked r dil hit
    exact (test a b).mp ((cpl.2.2 ax by' M N m).mpr ((test x y).mpr hit))

theorem st_pull (r : ReturnsAt K e f o) (cpl : Coupled K D)
    (ax : D a x) (by' : D b y) (cu : D c u) (dv : D d v)
    (s : SameProbes (Links K) x y u v) : SameProbes (Links K) a b c d :=
  fun U dil => (st_transport r cpl ax by' U dil).trans
    ((s U dil).trans (st_transport r cpl cu dv U dil).symm)

/-- Hold the first coordinate fixed and let the second vary freely.
    All points on this line have the same reading at the axial anchor. -/
theorem st_line (p : Spine Q e f o) (g : Grid Q e f y b x) :
    SameProbes Q y y x y := by
  obtain ⟨_,adj⟩ := adjoint_exists p g.1
  obtain ⟨_,mul⟩ := p.product g.1 adj.1
  have xy := pair_grid p g (p.row_zero g.1) adj (adjoint_zero p) mul
    (p.times_zero_right g.2.1)
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis mul) p.origin)
  exact (probe_equal p (line_pair p g.1 adj mul) xy).mpr rfl

/-- Choose a second anchor before seeing the target. Two points
    on the first line suffice to reproduce any desired reading there. -/
theorem st_plane (p : Spine Q e f o) (ry : Radial Q e y) :
    ∃ v, ¬ Origin Q v ∧ SameProbes Q y y v y ∧
      ∀ t, ∃ w, SameProbes Q y y w y ∧ SameProbes Q w v t v := by
  obtain ⟨v,gv⟩ := p.incidence.make p.moves ry (show Radial Q e e from .inl rfl)
  refine ⟨v,?_,st_line p gv,?_⟩
  · intro bad
    have atZero := p.pin bad
    subst v
    have eq := p.height gv (p.row_zero (zero_axis p.origin)) (fun _ => Iff.rfl)
    exact p.unit (eq.symm ▸ p.origin)
  intro t
  obtain ⟨_,adj⟩ := adjoint_exists p ry
  obtain ⟨_,mul⟩ := p.product ry adj.1
  obtain ⟨u,ru,vt,_⟩ := pair_value p t v
  obtain ⟨b,sum⟩ := (Seed.moves p.incidence p.moves).solve p.origin (product_axis mul) ru
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨w,gw⟩ := p.incidence.make p.moves ry rb
  have wv := pair_grid p gw gv adj (adjoint_unit p) mul (p.unit_right rb) sum
  exact ⟨w,st_line p gw,(probe_equal p wv vt).mpr rfl⟩

theorem st_sweep (r : ReturnsAt K e f o) (y : X) :
    ∃ v, ¬ Origin (Links K) v ∧ SameProbes (Links K) y y v y ∧
      ∀ t, ∃ w, SameProbes (Links K) y y w y ∧ SameProbes (Links K) w v t v := by
  obtain ⟨y',D,cpl,yy,al⟩ := r.rawOrient y
  obtain ⟨v',nv,sv,all⟩ := st_plane r.spine ((r.spine.aligned_axis _).mp al)
  obtain ⟨v,vv⟩ := cpl.2.1 v'
  refine ⟨v,fun bad => nv ((cpl.bridge.origin vv).mp bad),st_pull r cpl yy yy vv yy sv,?_⟩
  intro t
  obtain ⟨t',tt⟩ := cpl.1 t
  obtain ⟨w',sw,st⟩ := all t'
  obtain ⟨w,ww⟩ := cpl.2.1 w'
  exact ⟨w,st_pull r cpl yy yy ww yy sw,st_pull r cpl ww vv tt vv st⟩

#print axioms st_transport
#print axioms st_pull
#print axioms st_line
#print axioms st_plane
#print axioms st_sweep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
