import ReturnReflexFactor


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

/-- Move one input so that every comparison with a stationary
    probe agrees with the joint change on the two inputs. -/
def rf_reproduce (Q M : X → X → Prop) (w z : X) :=
  ∀ {k u v}, M w u → M k v → ev_link Q z k u v

theorem rf_separate (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (same : ∀ k, ev_link Q x k y k) : SameRow Q x y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,d,gy⟩ := p.cover y
  have read {i j u : X} (g : Grid Q e f i j u) : Area Q e f u f i :=
    ⟨_,_,_,_,_,_,g,p.incidence.mark p.origin,p.unit_right g.1,
      p.times_zero_right g.2.1,op.commute p.origin (op.plus_zero g.1 p.origin)⟩
  have ac := (ev_area p ab (read gx) (read gy)).mp (same f)
  subst c
  obtain ⟨_,n,_,rn,_,hn⟩ := id anc
  obtain ⟨k,gk⟩ := p.incidence.make p.moves rn (show Radial Q e e from .inl rfl)
  obtain ⟨_,s⟩ := op.sum_exists p.origin gx.1 gx.2.1
  have first := (area_sum_columns p anc gx gk hn _).mpr s
  have second := ((ev_path p).mp (same k)).area p ab first
  have eq := op.cancel p.origin s ((area_sum_columns p anc gy gk hn _).mp second)
  subst d
  exact p.labels gx gy

/-- The pointwise readout of an arbitrary permitted change is
    precisely the dilation giving its measured factor. -/
theorem rf_reproduce_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) (v : ev_measure Q M e a) :
    rf_reproduce Q M w z ↔ ProjectiveScale Q e a w z := by
  obtain ⟨D,d,de,all⟩ := v
  apply Iff.trans _ (ev_scale_iff p d de)
  constructor
  · intro h
    obtain ⟨b,db⟩ := d.total w
    obtain ⟨_,mw⟩ := m.1 w
    refine ⟨b,db,rf_separate p anc ab ?_⟩
    intro k
    obtain ⟨_,mk⟩ := m.1 k
    exact ev_reverse (ev_trans (h mw mk) (all mw mk db rfl))
  rintro ⟨_,dw,bz⟩ k i j mi mj
  exact ev_reverse (ev_trans (all mi mj dw rfl) (ev_rows bz (fun _ => Iff.rfl)))

theorem rf_unit (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_reproduce Q M e z ↔ ev_measure Q M e z := by
  obtain ⟨a,ra,v,uniq⟩ := ev_uniform p ab m
  constructor
  · intro u
    have sc := (rf_reproduce_iff p anc ab m v).mp u
    obtain ⟨_,_,t,d,de,dt,row⟩ := sc
    have eq := (p.aligned_axis z).mp ⟨t,d.ray dt,row⟩
    have s := pj_same p (ev_radial p ra) (show ProjectiveScale Q e a e z from
      ⟨ra,_,_,d,de,dt,row⟩)
    exact (p.incidence.coords p.moves (p.row_zero ra) (p.row_zero eq) s).1 ▸ v
  intro h
  exact (rf_reproduce_iff p anc ab m h).mpr (ev_radial p (uniq _ h ▸ ra))

#print axioms rf_reproduce
#print axioms rf_separate
#print axioms rf_reproduce_iff
#print axioms rf_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
