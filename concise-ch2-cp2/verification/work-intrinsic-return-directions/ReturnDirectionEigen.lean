import ReturnDirectionColumns
import ReturnDirectionQuad
import ReturnDirectionSwapAxes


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

/-- The direction is a property of the incidence row. This avoids
    assuming decidable equality or separate names for all rows. -/
def dr_invariant (Q : X → X → Prop) (M : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ Aligned Q x y

/-- Every paired symmetry has a live invariant direction on its first leg.
    The second leg follows by interchanging the legs. -/
def dr_spectral (K : X → X → X → Prop) :=
  ∀ M N, dr_pair K M N → dr_invariant (Links K) M

/-- In the pulled back columns the invariant direction (1,x) satisfies
    x(a+bx)=c+dx. When b vanishes the second axis itself works. -/
theorem dr_eigen (r : ReturnsAt K e f o) (full : cl_full K) : dr_spectral K := by
  intro M N motion
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨y,ny⟩ := motion.2.1.2 e
  obtain ⟨z,nz⟩ := motion.2.1.2 f
  obtain ⟨a,b,ra,rb,fy,col⟩ := dr_column p y
  obtain ⟨c,d,rc,rd,fz,row⟩ := dr_column p z
  rcases p.split rb with ho|nb
  · obtain rfl := p.pin ho
    obtain ⟨v,mf⟩ := motion.1.1 f
    exact ⟨f,v,p.upright,mf,dr_align p (p.incidence.mark p.origin)
      (dr_image r motion ny nz mf fy fz) (p.times_zero_right rd) (p.unit_right rd)⟩
  obtain ⟨x,_,_,_,_,rx,bx,au,dx,cw,vx⟩ := dr_quadratic r full ra rb rc rd nb
  obtain ⟨u,gu⟩ := p.incidence.make p.moves (.inl rfl) rx
  obtain ⟨v,mu⟩ := motion.1.1 u
  have gv := dr_image r motion ny nz mu (col gu (p.unit_left ra) (ab bx) au)
    (row gu (p.unit_left rc) (ab dx) cw)
  refine ⟨u,v,?_,mu,dr_align p gu gv (p.unit_right au.1) vx⟩
  intro zero
  obtain rfl := p.pin zero
  have eq := (p.incidence.coords p.moves gu (p.row_zero (zero_axis p.origin))
    (fun _ => Iff.rfl)).1
  exact p.unit (eq.symm ▸ p.origin)

#print axioms dr_invariant
#print axioms dr_spectral
#print axioms dr_eigen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
