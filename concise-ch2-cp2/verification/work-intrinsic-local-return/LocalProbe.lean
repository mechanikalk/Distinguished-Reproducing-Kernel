import LocalRotationRead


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

/-- A neighbor of the mark cannot be the exceptional point.
    This proof does not presume an incident partner of e. -/
theorem lg_exclude (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (nc : Varies K) : ¬ Links K e o := by
  intro eo
  have path : PathEquation K e f o (JointStop K e f o) := g
  have s := g.productive.mp (Contrast.populated ⟨⟨_,_,eo⟩,nc⟩)
  rcases lg_scan s with stay|⟨z,hz⟩
  · have flat (x : X) (hit : Links K e x) : Aligned (Links K) e x := by
      obtain ⟨u,D,c,xu,a,r,h⟩ := near x hit
      have row := stay D (c.lift path (contact_addresses path eo)) _ _ xu
      exact ⟨a,r,fun v => (h v).trans (row v).symm⟩
    have out : ¬ Partner K e o := fun p => lg_outside g cov eo p nc flat p
    have oe : o≠e := fun eq => out (eq.symm ▸ pair_self K e)
    have apart : ¬ ∃ y, Links K e y ∧ Links K o y := by
      obtain ⟨_,rfl|no,row⟩ := flat _ eo
      · exact (out (path.row_pair row)).elim
      exact fun ⟨_,h,k⟩ => no ⟨_,h,(row _).mpr k⟩
    obtain ⟨_,sl,me⟩ := s.slides
    have miss := blank_probe apart (sl.along me)
    have off (a : Aligned (Links K) e f) : False :=
      (cov f a).elim (fun eq => miss.2 (eq.symm ▸ eo)) (fun p => g.apart s oe (pair_back p))
    apply off
    refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨y,ey,fy⟩
    exact (cov y (flat y ey)).elim (fun h => miss.1 (h ▸ links_swap fy))
      (fun p => off (lg_transfer flat p (links_swap fy)))
  rcases cov z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩ with eq|p
  · exact hz e (eq.symm ▸ links_swap eo)
  exact p.live (fun h => h o eo) hz

/-- One arbitrary incident point at e suffices. Read its address
    on the pencil, then rule out the exceptional address. -/
theorem lg_probe (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (nc : Varies K) (ex : Links K e x) :
    ∃ t, Partner K e t ∧ Links K e t := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨t,rad,p⟩ := contact_addresses path ex x
  have line : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  have m : LinkedPair K Eq Eq :=
    ⟨line,line,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
  have et := links_swap ((p Eq Eq e e m rfl rfl).mp (links_swap ex))
  exact ⟨t,(cov t ⟨_,rad,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => lg_exclude g cov near nc (eq ▸ et)),et⟩

theorem lg_prepare (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (loc : LocalEdges K e f) (near : lg_near K e) (ex : Links K e x)
    (many : ∃ a b : X, a≠b) :
    Origin (Links K) o ∧ RawOrient K e ∧ ∃ t, Partner K e t ∧ Links K e t := by
  have pop : Seed.Populated K := ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
    (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have nc := g.varies (g.productive.mp pop) many
  obtain ⟨t,p,q⟩ := lg_probe g cov near nc ex
  exact ⟨lg_silent g cov q p nc near,(lr_iff g cov loc q p nc).mpr near,t,p,q⟩

#print axioms lg_exclude
#print axioms lg_probe
#print axioms lg_prepare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
