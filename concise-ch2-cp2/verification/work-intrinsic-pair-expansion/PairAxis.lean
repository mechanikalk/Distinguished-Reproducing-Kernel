import PairGrowth
import PairReflectDouble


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

/-- One application of a linked motion takes the incidence profile of e
    to the requested name. No second application is tested. -/
def pp_axis (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Aligned (Links K) e a → a=o ∨ ∃ M N, LinkedPair K M N ∧
    ∀ y, (∃ x, SameRow (Links K) e x ∧ M x y) ↔ y=a

theorem pp_axis_of (r : ReturnsAt K e f o) : pp_axis K e o := by
  intro a al
  rcases r.1.2.2.1.1 a al with eq|⟨M,N,m,ea⟩
  · exact .inl eq
  refine .inr ⟨M,N,m,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,row,xy⟩
    apply r.1.2.2.1.regular r.active r.spine.origin al
    intro z
    obtain ⟨t,tz⟩ := m.2.1.2.1 z
    exact (m.link ea tz).symm.trans ((row t).trans (m.link xy tz))
  rintro rfl
  exact ⟨e,fun _ => Iff.rfl,ea⟩

theorem pp_cover (h : pp_axis K e o) : AxisCover K e o := by
  intro a al
  rcases h a al with eq|⟨M,N,m,p⟩
  · exact .inl eq
  obtain ⟨y,ey⟩ := m.1.1 e
  have ya := (p y).mp ⟨e,fun _ => Iff.rfl,ey⟩
  exact .inr ⟨M,N,m,ya ▸ ey⟩

theorem pp_orbit (h : pp_axis K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) : AxisOrbit K e o := by
  refine ⟨pp_cover h,?_⟩
  intro a b pa pb
  obtain ⟨M,N,m,p⟩ := (h b pb.aligned).resolve_left
    (fun eq => pb.live ne (eq.symm ▸ ho))
  obtain ⟨c,rad,row⟩ := (pair_then (pair_back pa) pb).aligned
  obtain ⟨x,xc⟩ := m.1.2.1 c
  obtain ⟨y,ey⟩ := m.1.1 e
  have eb : M e b := (show y=b from (p y).mp ⟨e,fun _ => Iff.rfl,ey⟩) ▸ ey
  have cb : c=b := by
    refine (p c).mp ⟨x,?_,xc⟩
    intro t
    obtain ⟨v,tv⟩ := m.2.1.1 t
    exact (m.link eb tv).trans ((row v).symm.trans (m.link xc tv).symm)
  exact cb ▸ rad

theorem pp_base :
    (OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      ReturnsAt K e f o := by
  constructor
  · rintro ⟨g,h,near,test⟩
    have cov := pp_cover h
    obtain ⟨x,ex⟩ : ∃ x, Links K e x := by
      obtain ⟨x,_,_,_,ex,_⟩ := test
      exact ⟨x,ex⟩
    have pop : Seed.Populated K :=
      ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
    have nc := g.varies (g.productive.mp pop) (px_many test)
    obtain ⟨_,pt,et⟩ := lg_probe g cov near nc ex
    have ho := lg_silent g cov et pt nc near
    have edges := px_edges ho cov g et pt near test
    exact lg_return g (pp_orbit h ho (fun z => z x ex)) ho pt et
      (lr_orient ho cov edges g et pt near) edges
  exact fun r => ⟨r.2,pp_axis_of r,fun x _ => r.rawOrient x,px_cross_of_return r⟩

#print axioms pp_axis
#print axioms pp_axis_of
#print axioms pp_cover
#print axioms pp_orbit
#print axioms pp_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
