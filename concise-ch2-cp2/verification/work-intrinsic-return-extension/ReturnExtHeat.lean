import ReturnExtRadius
import ReturnExtPositive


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- The exact radius and the thermal square are determined by
    the meeting, irrespective of the other witnesses. -/
theorem ex_square (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) (s : sc_pair (Links K) D D) (ba : D b a)
    (ax : Adjoint (Links K) e f a x) (ay : Times (Links K) e f a x y) :
    SquareValue (Links K) e f b ∧ Times (Links K) e f b b y := by
  obtain ⟨sb,_,_,ud,db⟩ := ex_unit r g ez bz s ba
  exact ⟨sb,ex_positive_norm r (norm_square_fixed r.spine sb) ud
    ((geometry r).2.2.1 db) ax ay⟩

/-- Reproducing single arrows by one common step supplies the
    response even at points off the reference axis. -/
theorem ex_heat (r : ReturnsAt K e f o) (h : ex_once (Links K)) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  have p := r.spine
  apply ordered_heat_all r
  rintro y ⟨a,x,ax,ay⟩
  rcases rl_one_hit (rl_once_of r) ax.radial with eq|⟨⟨M,N,m,ea⟩,_⟩
  · subst a
    have eq := p.incidence.rays.single ay (p.times_zero_left ax.1)
    subst y
    have zero := p.times_zero_left (zero_axis p.origin)
    exact ⟨o,⟨o,o,adjoint_zero p,zero⟩,zero⟩
  obtain ⟨_,_,_,_,b,g,s,ez,bz,ba⟩ := h M N (sc_basic m) e a ea
  exact ⟨b,ex_square r g ez bz s ba ax ay⟩

/-- On a common arrow the meeting cannot spend any nontrivial
    part of the motion in the norm factor. -/
theorem ex_lock (r : ReturnsAt K e f o)
    (g : sc_pair (Links K) U V) (ez : U e z) (bz : V b z)
    (s : sc_pair (Links K) D D) (ba : D b a) (ua : UnitFactor (Links K) e f a) :
    b=e := by
  obtain ⟨x,ax,ay⟩ := ua
  obtain ⟨sb,bb⟩ := ex_square r g ez bz s ba ax ay
  exact ex_positive_unit r sb ⟨b,norm_square_fixed r.spine sb,bb⟩

#print axioms ex_square
#print axioms ex_heat
#print axioms ex_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
