import ReturnProjectivityComponents
import ReturnProjectivitySpan
import ReturnProjectivityRightFrame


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

/-- The eigenvalue on the mixed direction equals each of the
    eigenvalues on the two spanning directions. -/
theorem pj_values (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : ¬ Aligned Q x y) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (mx : M x i) (my : M y j) (mz : M z w)
    (kx : ProjectiveScale Q e k x i) (ly : ProjectiveScale Q e l y j)
    (hz : ProjectiveScale Q e h z w) : k=h ∧ l=h := by
  obtain ⟨a,b,u,v,ax,byv,s⟩ := pj_span p nx ny xy z
  obtain ⟨na,nb⟩ := pj_mixed p xz yz ax byv s
  obtain ⟨_,mu⟩ := m.1.1 u
  obtain ⟨_,mv⟩ := m.1.1 v
  obtain ⟨_,hu⟩ := scale_full p hz.1 u
  obtain ⟨_,hv⟩ := scale_full p hz.1 v
  obtain ⟨_,ha⟩ := p.product hz.1 ax.1
  obtain ⟨_,hb⟩ := p.product hz.1 byv.1
  obtain ⟨_,ka⟩ := p.product kx.1 ax.1
  obtain ⟨_,lb⟩ := p.product ly.1 byv.1
  have ku := pj_component p ab m mx mu kx ax
  have lv := pj_component p ab m my mv ly byv
  obtain ⟨rfl,rfl⟩ := pj_span_unique p nx ny xy
    (pj_compose p ax ku ka) (pj_compose p byv lv lb) (pj_add p m mu mv mz s)
    (pj_compose p ax hu ha) (pj_compose p byv hv hb) (pj_distribute p s hu hv hz)
  exact ⟨p.cancel_right na ka ha,p.cancel_right nb lb hb⟩

/-- The three fixed directions force a single multiplier on every
    point, including every allowed representative of the output. -/
theorem pj_scalar (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (nz : ¬ Origin Q z)
    (xy : ¬ Aligned Q x y) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (fx : pj_fixes Q M x) (fy : pj_fixes Q M y) (fz : pj_fixes Q M z) :
    ∃ k, ∀ u v, M u v → ProjectiveScale Q e k u v := by
  obtain ⟨_,mx,ix⟩ := fx
  obtain ⟨_,my,iy⟩ := fy
  obtain ⟨_,mz,iz⟩ := fz
  obtain ⟨k,kx⟩ := along_scale p nx ix
  obtain ⟨l,ly⟩ := along_scale p ny iy
  obtain ⟨h,hz⟩ := along_scale p nz iz
  obtain ⟨rfl,rfl⟩ := pj_values p ab m nx ny xy xz yz mx my mz kx ly hz
  refine ⟨l,?_⟩
  intro u v mu
  obtain ⟨_,_,_,_,a,b,s⟩ := pj_span p nx ny xy u
  exact pj_combine p ab m mx my mu kx ly a b s

theorem pj_three_iff (p : Spine Q e f o) : pj_three Q ↔ Abelian Q e f := by
  refine ⟨pj_commutative p,?_⟩
  intro ab M N m x y z nx ny nz xy xz yz fx fy fz w
  obtain ⟨_,all⟩ := pj_scalar p ab m nx ny nz xy xz yz fx fy fz
  obtain ⟨v,mv⟩ := m.1.1 w
  exact ⟨v,mv,pj_direction (all w v mv)⟩

#print axioms pj_values
#print axioms pj_scalar
#print axioms pj_three_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
