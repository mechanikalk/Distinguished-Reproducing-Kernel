import LocalOrigin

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


/-- One point can be carried onto the marked line. -/
def lr_reaches (K : X → X → X → Prop) (e x : X) :=
  ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y

theorem lr_chain (c : Coupled K D) (dx : D x y) (hy : lr_reaches K e y) :
    lr_reaches K e x := by
  obtain ⟨z,M,m,yz,az⟩ := hy
  refine ⟨z,Chain D M,⟨?_,?_,?_⟩,⟨y,dx,yz⟩,az⟩
  · intro a
    obtain ⟨u,au⟩ := c.1 a
    obtain ⟨b,ub⟩ := m.1 u
    exact ⟨b,u,au,ub⟩
  · intro b
    obtain ⟨u,ub⟩ := m.2.1 b
    obtain ⟨a,au⟩ := c.2.1 u
    exact ⟨a,u,au,ub⟩
  rintro _ _ _ _ ⟨_,xu,ua⟩ ⟨_,yv,vb⟩ P R g
  exact (c.2.2 xu yv P R g).trans (m.2.2 ua vb P R g)

/-- A paired move transfers the test to every partner of the mark.
    The same coupled relation works on the two points. -/
theorem lr_partner (test : lg_near K e) (p : Partner K e a) (hit : Links K x a) :
    lr_reaches K e x := by
  obtain ⟨M,N,m,ea⟩ := p
  obtain ⟨u,ux⟩ := m.2.1.2.1 x
  obtain ⟨z,D,c,uz,az⟩ := test u ((m.link ea ux).mpr (links_swap hit))
  obtain ⟨v,xv⟩ := c.1 x
  obtain ⟨i,ie⟩ := c.2.1 e
  have ai : Aligned (Links K) i u := four_aligned c.bridge.flip ie uz az
  exact ⟨v,D,c,xv,four_aligned c.bridge ie xv ((m.2.1.2.2 ux i).mp ai)⟩

theorem lr_push (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (r : lr_reaches K e x) (hit : Links K x t) :
    ∃ y D, Coupled K D ∧ D x y ∧ Partner K e y := by
  obtain ⟨y,D,c,xy,al⟩ := r
  refine ⟨y,D,c,xy,(cov y al).resolve_left ?_⟩
  intro eq
  subst y
  exact (c.bridge.origin xy).mpr ho t hit

theorem lr_onward (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (test : lg_near K e) (r : lr_reaches K e y) (hit : Links K x y) :
    lr_reaches K e x := by
  obtain ⟨z,D,c,yz,pz⟩ := lr_push ho cov r (links_swap hit)
  obtain ⟨u,xu⟩ := c.1 x
  exact lr_chain c xu (lr_partner test pz ((c.bridge.edge xu yz).mp hit))

/-- A point whose address is a partner reaches the line by testing one
    neighbor of that partner. Any remaining point reads as the origin. -/
theorem lr_address (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (et : Links K e t) (pt : Partner K e t) (test : lg_near K e)
    (addr : Address K e x) : lr_reaches K e x ∨ Same (Links K) e x o := by
  obtain ⟨a,ra,p⟩ := addr
  rcases cov a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|pa
  · subst a
    right
    intro u ru
    rcases cov u ⟨_,ru,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,eu⟩
    · subst u
      exact ⟨fun hit => (ho x (links_swap hit)).elim,fun hit => (ho o hit).elim⟩
    exact p _ _ _ _ m eu eu
  obtain ⟨u,⟨M,N,m,eu⟩,au⟩ := lg_move et pt pa
  exact .inl (lr_partner test ⟨M,N,m,eu⟩ ((p _ _ _ _ m eu eu).mpr au))

#print axioms lr_reaches
#print axioms lr_chain
#print axioms lr_partner
#print axioms lr_push
#print axioms lr_onward
#print axioms lr_address
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
