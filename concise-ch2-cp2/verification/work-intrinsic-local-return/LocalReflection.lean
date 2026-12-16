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


/-- Inspect edges only at first endpoints incident to one of the two marks. -/
def lr_patch (K : X → X → X → Prop) (e f : X) :=
  ∀ x z, Links K x z → (Links K e x ∨ Links K f x) →
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w

theorem lr_fhit (et : Links K e t) (loc : lr_patch K e f) :
    ∃ y, Links K y f := by
  obtain ⟨y,_,ty,_⟩ := loc t e (links_swap et) (.inl et)
  exact ⟨y,(mark_test ty).1.mp (links_swap et)⟩

/-- Read the address to obtain a witnessed contact on the first line,
    or agreement with the origin on every partner. -/
theorem lr_touch (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (et : Links K e t) (pt : Partner K e t) (addr : Address K e x) : (∃ u, Partner K e u ∧ Links K x u) ∨ Same (Links K) e x o := by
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
  exact .inl ⟨u,⟨M,N,m,eu⟩,(p _ _ _ _ m eu eu).mpr au⟩

/-- Pull a partner probe of the image back to a partner probe of f.
    This uses the probe equation on the paired motions. -/
theorem lr_pull (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (xv : D x v) (pa : Partner K e a) (va : Links K v a) :
    ∃ b, Partner K f b ∧ Links K x b := by
  obtain ⟨M,N,m,ua⟩ := pair_then (pair_back pu) pa
  obtain ⟨b,fb⟩ := m.1.1 f
  have probe := (m.probe_row ua (z:=u) (x:=v) (fun _ => Iff.rfl)).mpr va
  exact ⟨b,⟨_,_,m,fb⟩,(m.probe_row fb (z:=f) (fun _ => Iff.rfl)).mp
    ((c.2.2 xv fu M N m).mpr probe)⟩

theorem lr_marked (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    ∃ a, (Partner K e a ∨ Partner K f a) ∧ Links K x a := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path et
  rcases lr_touch ho cov et pt (addr x) with ⟨a,pa,xa⟩|xo
  · exact ⟨_,.inl pa,xa⟩
  obtain ⟨v,xv⟩ := c.1 x
  rcases lr_touch ho cov et pt (addr v) with ⟨a,pa,va⟩|vo
  · obtain ⟨b,pb,xb⟩ := lr_pull c fu pu xv pa va
    exact ⟨_,.inr pb,xb⟩
  obtain ⟨M,N,m,eu⟩ := pu
  have fo : Same (Links K) f x o := by
    intro i ri
    obtain ⟨w,iw⟩ := c.1 i
    have aw := total_on_axis m eu (four_aligned c.bridge fu iw ⟨_,ri,fun _ => Iff.rfl⟩)
    refine ⟨fun xi => ?_,fun oi => (ho i oi).elim⟩
    exact (ho w ((total_on_line vo aw).mp ((c.bridge.edge xv iw).mp xi))).elim
  exact (ho z ((g.joint xo fo z).mp xz)).elim

/-- Use opposite legs on the two endpoints to return the observed
    edge to the original one. Both reflections survive the move. -/
theorem lr_extend (loc : lr_patch K e f) (m : LinkedPair K M N) (ia : M i a)
    (mark : i=e ∨ i=f) (xa : Links K x a) (xz : Links K x z) :
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w := by
  obtain ⟨u,ux⟩ := m.2.1.2.1 x
  obtain ⟨v,vz⟩ := m.1.2.1 z
  have iu := (m.link ia ux).mpr (links_swap xa)
  have view : Links K e u ∨ Links K f u := by
    rcases mark with rfl|rfl
    · exact .inl iu
    exact .inr iu
  obtain ⟨b,d,ub,vd,bd⟩ := loc u v ((m.swap.link ux vz).mpr xz) view
  obtain ⟨y,by'⟩ := m.2.1.1 b
  obtain ⟨w,dw⟩ := m.1.1 d
  exact ⟨y,w,reflect_move m.swap ux by' ub,reflect_move m vz dw vd,(m.swap.link by' dw).mp bd⟩

theorem lr_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (loc : lr_patch K e f) : LocalEdges K e f := by
  obtain ⟨_,yf⟩ := lr_fhit et loc
  obtain ⟨_,_,c,fu,pu⟩ :=
    lr_push ho cov (lr_second ho cov g et pt near yf) (links_swap yf)
  intro x z xz
  obtain ⟨a,pa,xa⟩ := lr_marked ho cov g et pt c fu pu xz
  rcases pa with ⟨_,_,m,ea⟩|⟨_,_,m,fa⟩
  · exact lr_extend loc m ea (.inl rfl) xa xz
  exact lr_extend loc m fa (.inr rfl) xa xz

#print axioms lr_patch
#print axioms lr_fhit
#print axioms lr_touch
#print axioms lr_pull
#print axioms lr_marked
#print axioms lr_extend
#print axioms lr_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
