import StateOffset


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

/-- Reproduce all readings against any live anchor, avoiding any
    finite list of rows. The inputs need not themselves be emitted. -/
theorem st_at (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (a b : X) {S : X → Prop} (fs : Batch S) :
    ∃ x, SameProbes (Links K) a b x y ∧ ∀ t, S t → ¬ SameRow (Links K) x t := by
  have p := r.spine
  obtain ⟨y',D,cpl,yy,al⟩ := r.rawOrient y
  have br := cpl.bridge
  obtain ⟨h,rh,_,fresh⟩ := cl_height r (cl_heights p fs br)
  obtain ⟨q,rq,pair,_⟩ := pair_value p a b
  obtain ⟨z,j,g,zy⟩ := cl_lift p ((p.aligned_axis _).mp al)
    (fun t => ny ((br.origin yy).mpr t)) rq rh
  obtain ⟨x,xz⟩ := br.right z
  have same := (probe_equal p pair zy).mpr rfl
  refine ⟨x,fun U dil => (same U dil).trans (st_transport r cpl xz yy U dil).symm,?_⟩
  intro t st same
  obtain ⟨l,tl⟩ := br.left t
  obtain ⟨_,_,gg⟩ := p.cover l
  have zl : SameRow (Links K) z l := by
    intro m
    obtain ⟨n,nm⟩ := br.right m
    exact (br.edge xz nm).symm.trans ((same n).trans (br.edge tl nm))
  exact fresh ⟨t,st,l,_,tl,(p.height g gg zl).symm ▸ gg⟩


/-- In particular the first step can always leave any finite state
    containing a live point. -/
theorem st_first (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    {S : X → Prop} (sy : S y) (fs : Batch S) :
    ∃ v, st_step K S v ∧ SameProbes (Links K) y y v y ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) v w) := by
  obtain ⟨v,s,f⟩ := st_at r ny y y (Release.finite_next r fs)
  exact ⟨v,st_new r sy sy ny s,s,f⟩

/-- Looking from any one fresh copy, the first copies already
    realize every comparison in the table, in both directions. -/
theorem st_read (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    (a b : X) :
    ∃ w, SameProbes (Links K) y y w y ∧ SameProbes (Links K) a b w v ∧
      ∀ z, (K a b z ↔ K w v z) ∧ (K b a z ↔ K v w z) := by
  obtain ⟨nv,all⟩ := st_every r ny same fresh
  obtain ⟨t,st,_⟩ := st_at r nv a b (Release.single y)
  obtain ⟨w,sw,s⟩ := all t
  have h : SameProbes (Links K) a b w v := fun U d => (st U d).trans (s U d).symm
  exact ⟨w,sw,h,cl_copy r h⟩

#print axioms st_at
#print axioms st_first
#print axioms st_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
