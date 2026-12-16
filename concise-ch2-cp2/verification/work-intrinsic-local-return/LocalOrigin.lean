import LocalScan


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

theorem lg_quiet (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (out : ¬ Partner K e o)
    (a : Aligned (Links K) e o) {v : X} (pv : Partner K e v) : ¬ Links K o v := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have fix {u : X} (p : Partner K o u) : u=o := by
    have h : Aligned (Links K) e u := by
      obtain ⟨_,_,m,ou⟩ := p
      exact (m.1.2.2 ou e).mp a
    exact (cov _ h).resolve_right (fun q => out (pair_then q (pair_back p)))
  have no : ¬ ∃ u, Links K e u ∧ Links K o u := by
    obtain ⟨_,rfl|no,row⟩ := a
    · exact (out (path.row_pair row)).elim
    exact fun ⟨_,h,k⟩ => no ⟨_,h,(row _).mpr k⟩
  intro ov
  obtain ⟨_,_,m,vt⟩ := pair_then (pair_back pv) pt
  obtain ⟨u,ou⟩ := m.2.1.1 o
  have eq := fix ⟨_,_,m.swap,ou⟩
  exact no ⟨t,edge,eq ▸ links_swap ((m.link vt ou).mp (links_swap ov))⟩

/-- If every neighbor lies on the pencil, all addresses force the
    same conclusion for every point, including the second mark. -/
theorem lg_off_axis (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (nc : Varies K) :
    ¬ ∀ u, Links K e u → Aligned (Links K) e u := by
  intro flat
  have path : PathEquation K e f o (JointStop K e f o) := g
  have s := g.productive.mp (Contrast.populated ⟨⟨_,_,edge⟩,nc⟩)
  have out := lg_outside g cov edge pt nc flat
  have quiet {v : X} (pv : Partner K e v) (ov : Links K o v) : False :=
    lg_quiet g cov edge pt out (lg_transfer flat pv (links_swap ov)) pv ov
  have all (x : X) : Aligned (Links K) e x := by
    obtain ⟨a,p⟩ := contact_addresses path edge x
    rcases cov _ ⟨_,p.1,fun _ => Iff.rfl⟩ with eq|pa
    · subst a
      refine ⟨x,.inr ?_,fun _ => Iff.rfl⟩
      rintro ⟨y,ey,xy⟩
      have py := (cov y (flat _ ey)).resolve_left
        (fun u => quiet (pair_self K e) (links_swap (u ▸ ey)))
      obtain ⟨M,N,m,ey'⟩ := py
      exact quiet ⟨M,N,m,ey'⟩ ((p.2 M N y y m ey' ey').mp xy)
    exact lg_address edge pt flat p pa
  have oe : o≠e := fun eq => out (eq.symm ▸ pair_self K e)
  have fo := (cov f (all f)).resolve_right (fun h => g.apart s oe (pair_back h))
  subst f
  obtain ⟨_,sl,me⟩ := s.slides
  have active : ¬ Origin (Links K) o := by
    intro empty
    exact g.thin s (fun w => sl.along me w (.inr (fun ⟨z,z1,_⟩ => empty z z1))) oe
  apply active
  intro y oy
  rcases cov y (all y) with eq|p
  · subst y
    exact quiet (pair_self K e) (links_swap ((sl.along me o (.inl rfl)).mp oy))
  exact quiet p oy

/-- A scan with no step would keep all transports. Completion would
    put every neighbor on the pencil. Thus the scan supplies an origin. -/
theorem lg_silent (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t)
    (nc : Varies K) (near : lg_near K e) : Origin (Links K) o := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have s := g.productive.mp (Contrast.populated ⟨⟨_,_,edge⟩,nc⟩)
  rcases lg_scan s with flat|⟨z,hz⟩
  · apply False.elim
    apply lg_off_axis g cov edge pt nc
    intro x ex
    obtain ⟨y,D,c,xy,a,r,h⟩ := near x ex
    have row := flat D (c.lift path (contact_addresses path edge)) _ _ xy
    exact ⟨a,r,fun v => (h v).trans (row v).symm⟩
  have eq := (cov z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
    (fun p => p.live (fun h => h t edge) hz)
  exact eq ▸ hz

#print axioms lg_quiet
#print axioms lg_off_axis
#print axioms lg_silent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
