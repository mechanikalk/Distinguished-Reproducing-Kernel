import ClosureMarkAxis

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


theorem cm_reverse (c : Coupled K D) : Coupled K (Reverse D) :=
  ⟨c.2.1,c.1,fun h k M N m => (c.2.2 h k M N m).symm⟩

/-- Some image of e always represents the transverse line.
    Neither a transverse normalization nor an exchange is assumed. -/
theorem cm_axis (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    Origin (Links K) o ∧ RawOrient K e ∧
      ∃ D i, Coupled K D ∧ D e i ∧ Partner K f i ∧
        ∀ a, Partner K e a → ¬ Links K i a := by
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  have nc := g.varies s many
  obtain ⟨t,pt,et⟩ := lg_probe g ax near nc ex
  have ho := lg_silent g ax et pt nc near
  obtain ⟨_,fy⟩ := cm_hit ho ax g s et pt near
  obtain ⟨u,D,c,fu,pu⟩ := lr_push ho ax (lr_second ho ax g et pt near (links_swap fy)) fy
  obtain ⟨i,ie⟩ := c.2.1 e
  have path : PathEquation K e f o (JointStop K e f o) := g
  have pi : Partner K f i :=
    total_orbit_transfer (c.lift path (contact_addresses path et)) fu ie pu (pair_self K e)
  exact ⟨ho,lr_global ho ax g et pt near c fu pu,Reverse D,i,cm_reverse c,ie,pi,
    fun _ pa => lr_cross_all ho s pi.aligned pa⟩

theorem cm_horizontal (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (addr : Address K e j) (quiet : Same (Links K) f o j) :
    Aligned (Links K) e j := by
  obtain ⟨a,p⟩ := addr
  have lo : Same (Links K) f a o := by
    intro b rb
    refine ⟨?_,fun hit => (ho b hit).elim⟩
    intro hit
    have pa := (cov a ⟨a,p.1,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho b (eq ▸ hit))
    exact (lr_cross_all ho s ⟨b,rb,fun _ => Iff.rfl⟩ pa (links_swap hit)).elim
  exact ⟨a,p.1,g.joint (flip (lr_read ho cov p)) (link lo quiet)⟩

/-- When the first image misses the whole marked orbit, the
    second image is forced back onto that orbit. -/
theorem cm_twice (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x)
    (c : Coupled K D) (ei : D e i) (ij : D i j)
    (quiet : ∀ a, Partner K e a → ¬ Links K i a) :
    Partner K f i ∧ Partner K e j := by
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  have nc := g.varies s many
  obtain ⟨t,pt,et⟩ := lg_probe g ax near nc ex
  have ho := lg_silent g ax et pt nc near
  obtain ⟨_,fy⟩ := cm_hit ho ax g s et pt near
  obtain ⟨_,_,l,fu,pu⟩ := lr_push ho ax (lr_second ho ax g et pt near (links_swap fy)) fy
  obtain ⟨_,xy⟩ := c.1 x
  have iy := (c.bridge.edge ei xy).mp ex
  have pi := (lr_split ho ax g s et pt l fu pu iy).resolve_left (by
    rintro ⟨a,pa,ia⟩
    exact quiet a pa ia)
  have lo : Same (Links K) i o j := by
    intro b rb
    obtain ⟨a,ab⟩ := c.2.1 b
    have aa := four_aligned c.bridge.flip ei ab ⟨b,rb,fun _ => Iff.rfl⟩
    refine ⟨fun hit => (ho b hit).elim,?_⟩
    intro hit
    have ia := (c.bridge.edge ij ab).mpr hit
    have pa := (ax a aa).resolve_left (fun eq => ho i (eq ▸ links_swap ia))
    exact (quiet a pa ia).elim
  have path : PathEquation K e f o (JointStop K e f o) := g
  have aj := cm_horizontal ho ax g s (contact_addresses path et j) ((cm_partner_same pi _ _).mp lo)
  exact ⟨pi,(ax j aj).resolve_left (fun eq =>
    (c.bridge.origin ij).mpr (eq.symm ▸ ho) _ iy)⟩

#print axioms cm_reverse
#print axioms cm_axis
#print axioms cm_horizontal
#print axioms cm_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
