import LocalWitness
import LocalNull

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


/-- A single motion preserves a shared contact of the two marks
    and sends the first mark to a point missed by its entire orbit.
    Neither marked image is prescribed. -/
def px_cross (K : X → X → X → Prop) (e f : X) :=
  ∃ x z D y, Links K e x ∧ Links K f x ∧ Links K e z ∧ Links K f z ∧
    Coupled K D ∧ D x z ∧ D e y ∧ ∀ a, Partner K e a → ¬ Links K y a

theorem px_many (test : px_cross K e f) : ∃ a b : X, a≠b := by
  obtain ⟨x,_,_,y,ex,_,_,_,_,_,_,quiet⟩ := test
  exact ⟨y,x,fun eq => quiet e (pair_self K e) (eq.symm ▸ links_swap ex)⟩

/-- Aligned points that share a comparison have identical rows. -/
theorem px_same (ay : Aligned (Links K) f y) (fz : Links K f z) (yz : Links K y z) :
    SameRow (Links K) f y := by
  obtain ⟨u,ru,row⟩ := ay
  have eq := ru.resolve_right (fun no => no ⟨z,fz,(row z).mpr yz⟩)
  exact eq.symm ▸ row

/-- An inverse image of e has no contact with any partner of e.
    Transport a supposed contact to the silent line through f. -/
theorem px_inverse (ho : Origin (Links K) o) (s : Productive K e f o)
    (c : Coupled K D) (ey : D e y) (je : D j e)
    (row : SameRow (Links K) f y) (a : X) (pa : Partner K e a) : ¬ Links K j a := by
  obtain ⟨b,ab⟩ := c.1 a
  obtain ⟨u,r,hy⟩ := total_aligned_flip (four_aligned c.bridge ey ab pa.aligned)
  have bf : Aligned (Links K) b f := ⟨u,r,fun v => (hy v).trans (row v).symm⟩
  exact fun hit => lr_cross ho s (total_aligned_flip bf) ((c.bridge.edge je ab).mp hit)

/-- The two forced rows suffice for exchange at every point.
    The witness relation need not choose identical representatives. -/
theorem px_reflect (c : Coupled K D) (ey : D e y) (je : D j e)
    (fy : SameRow (Links K) f y) (fj : SameRow (Links K) f j)
    (uv : D u v) : ReflectsAt K e f u v := by
  intro M N a b m ea fb
  have onE {z : X} : ProbeHit (Links K) M z e ↔ Links K z a :=
    m.probe_row ea (fun _ => Iff.rfl)
  exact ⟨onE.symm.trans ((c.2.2 uv ey M N m).trans (m.probe_row fb fy)),
    onE.symm.trans ((c.2.2 uv je M N m).symm.trans (m.probe_row fb fj))⟩

theorem px_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (test : px_cross K e f) : LocalEdges K e f := by
  obtain ⟨x,z,D,y,ex,fx,ez,fz,c,xz,ey,quiet⟩ := test
  have pop : Seed.Populated K :=
    et.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  obtain ⟨_,_,l,fu,pu⟩ :=
    lr_push ho cov (lr_second ho cov g et pt near (links_swap fx)) fx
  obtain ⟨j,je⟩ := c.2.1 e
  have ay := lr_other ho cov g s et l fu pu quiet
  have fy := px_same ay fz ((c.bridge.edge ey xz).mp ex)
  have aj := lr_other ho cov g s et l fu pu (px_inverse ho s c ey je fy)
  have fj := px_same aj fx ((c.bridge.edge je xz).mpr ez)
  intro a b ab
  obtain ⟨i,ai⟩ := c.1 a
  obtain ⟨k,bk⟩ := c.1 b
  exact ⟨i,k,px_reflect c ey je fy fj ai,px_reflect c ey je fy fj bk,
    (c.bridge.edge ai bk).mp ab⟩

#print axioms px_cross
#print axioms px_many
#print axioms px_same
#print axioms px_inverse
#print axioms px_reflect
#print axioms px_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
