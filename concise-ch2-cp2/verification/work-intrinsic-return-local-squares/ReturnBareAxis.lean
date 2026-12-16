import ReturnBareWitness
import ReturnBareTurn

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

variable {H J M : X → X → Prop}

/-- The first motion takes two steps to the target. Its first step and
    the transverse turn have a common endpoint in either order. -/
def wa_square (Q : X → X → Prop) (e a : X) (D H : X → X → Prop) :=
  ∃ J i u b, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i b ∧ H u b

def wa_axis (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  DistinctAxis Q e ∧ ∀ a, Radial Q e a → a=o ∨ ∃ H, wa_square Q e a D H

/-- Allow all names of the very same output row. -/
theorem wa_saturate (p : pmv_pair Q H J) : pmv_pair Q (Chain H (SameRow Q)) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := p.1.1 x
    exact ⟨y,y,xy,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,xy⟩ := p.1.2.1 y
    exact ⟨x,y,xy,fun _ => Iff.rfl⟩
  · rintro x y ⟨z,xz,r⟩ k
    apply (p.1.2.2 xz k).trans
    exact ⟨fun ⟨i,ri,h⟩ => ⟨i,ri,fun t => (h t).trans (r t)⟩,
      fun ⟨i,ri,h⟩ => ⟨i,ri,fun t => (h t).trans (r t).symm⟩⟩
  rintro x y u v ⟨z,xz,r⟩ yv xy
  exact (r v).mp (p.2.2 xz yv xy)

theorem wa_square_of (d : Bridge Q Q D) (p : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) (ix : Q i x)
    (eu : D e u) (xv : D x v) (hit : Chain H Q u v) :
    wa_square Q e a D (Chain H (SameRow Q)) := by
  obtain ⟨b,ib⟩ := d.left i
  obtain ⟨t,ut,tv⟩ := hit
  have ub := (ir_aligned d eu ib).mp (p.1.aligned ei)
  have bt := (p.1.2.2 ut b).mp (total_aligned_flip ub)
  have row := ge_touch bt ((d.edge ib xv).mp ix) tv
  exact ⟨J,i,u,b,wa_saturate p,⟨i,ei,fun _ => Iff.rfl⟩,
    ⟨a,ia,fun _ => Iff.rfl⟩,eu,ib,t,ut,fun z => (row z).symm⟩

theorem wa_forward (distinct : DistinctAxis Q e) (d : Bridge Q Q D)
    (w : wt_axis Q e o D) : wa_axis Q e o D := by
  refine ⟨distinct,?_⟩
  intro a ra
  rcases w a ra with eq|⟨H,J,x,y,p,h,xy,pin,u,v,eu,xv,hit⟩
  · exact .inl eq
  obtain ⟨i,ei,ia,ix⟩ := wa_reach p h xy pin
  exact .inr ⟨_,wa_square_of d p ei ia ix eu xv hit⟩

theorem wa_backward (ek : Q e k) (d : Bridge Q Q D)
    (w : wa_axis Q e o D) : wt_axis Q e o D := by
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx ek
  obtain ⟨y,xy,pin⟩ := wa_positive w.1 ra p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,pin,u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem wa_stage (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (r : wa_axis Q e o D) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) : cpx_base Q e o M := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨b,be⟩ := (pmx_contact sym step q).1
  exact wt_stage sym m oe (wa_backward (sym _ _ be) d r) q d fe split

#print axioms wa_square
#print axioms wa_axis
#print axioms wa_saturate
#print axioms wa_square_of
#print axioms wa_forward
#print axioms wa_backward
#print axioms wa_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
