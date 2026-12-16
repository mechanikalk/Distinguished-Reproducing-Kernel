import StateSharp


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

/-- In coordinates in which y is axial, its copies lie on one
    transverse line. A different row has nonzero second coordinate. -/
theorem st_offset (p : Spine Q e f o) (ry : Radial Q e y) (ny : ¬ Origin Q y)
    (same : SameProbes Q y y v y) (fresh : ¬ SameRow Q v y) :
    ∃ b, Grid Q e f y b v ∧ ¬ Origin Q b := by
  obtain ⟨a,b,g⟩ := p.cover v
  obtain ⟨_,adj⟩ := adjoint_exists p ry
  obtain ⟨_,m⟩ := p.product ry adj.1
  obtain ⟨_,n⟩ := p.product g.1 adj.1
  have vy := pair_grid p g (p.row_zero ry) adj (adjoint_zero p) n
    (p.times_zero_right g.2.1)
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis n) p.origin)
  obtain rfl := (probe_equal p (line_pair p ry adj m) vy).mp same
  have eq := p.cancel_right (adj.live p ny) n m
  subst a
  exact ⟨b,g,fun z => fresh (p.labels g ((p.pin z).symm ▸ p.row_zero ry))⟩

/-- Any fresh copy works as the second anchor. Solve for the height
    of the new endpoint by division by the adjoint of the offset. -/
theorem st_reach (p : Spine Q e f o) (g : Grid Q e f y b v) (nb : ¬ Origin Q b)
    (t : X) : ∃ w, SameProbes Q y y w y ∧ SameProbes Q w v t v := by
  obtain ⟨_,a⟩ := adjoint_exists p g.1
  obtain ⟨_,b'⟩ := adjoint_exists p g.2.1
  obtain ⟨_,m⟩ := p.product g.1 a.1
  obtain ⟨u,ru,vt,_⟩ := pair_value p t v
  obtain ⟨k,sum⟩ := (Seed.moves p.incidence p.moves).solve p.origin (product_axis m) ru
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨j,rj,jk,_⟩ := p.divide_right b'.1 (b'.live p nb) rk
  obtain ⟨w,gw⟩ := p.incidence.make p.moves g.1 rj
  have wv := pair_grid p gw g a b' m jk sum
  exact ⟨w,st_line p gw,(probe_equal p wv vt).mpr rfl⟩

theorem st_every (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    ¬ Origin (Links K) v ∧ ∀ t, ∃ w, SameProbes (Links K) y y w y ∧
      SameProbes (Links K) w v t v := by
  obtain ⟨y',D,cpl,yy,al⟩ := r.rawOrient y
  obtain ⟨v',vv⟩ := cpl.1 v
  have br := cpl.bridge
  have p := r.spine
  have sv : SameProbes (Links K) y' y' v' y' := fun U dil =>
    (st_transport r cpl yy yy U dil).symm.trans
      ((same U dil).trans (st_transport r cpl vv yy U dil))
  have sep : ¬ SameRow (Links K) v' y' := by
    intro h
    apply fresh
    intro i
    obtain ⟨j,ij⟩ := br.left i
    exact (br.edge vv ij).trans ((h j).trans (br.edge yy ij).symm)
  obtain ⟨b,g,nb⟩ := st_offset p ((p.aligned_axis _).mp al)
    (fun z => ny ((br.origin yy).mpr z)) sv sep
  constructor
  · intro nv
    have eq := p.pin ((br.origin vv).mp nv)
    subst v'
    exact nb ((p.height g (p.row_zero (zero_axis p.origin)) (fun _ => Iff.rfl)).symm ▸ p.origin)
  intro t
  obtain ⟨t',tt⟩ := br.left t
  obtain ⟨w',sw,st⟩ := st_reach p g nb t'
  obtain ⟨w,ww⟩ := br.right w'
  exact ⟨w,st_pull r cpl yy yy ww yy sw,st_pull r cpl ww vv tt vv st⟩

#print axioms st_offset
#print axioms st_reach
#print axioms st_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
