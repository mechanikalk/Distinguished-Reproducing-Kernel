import ReturnExtMeet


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

/-- Meeting at z when the first point is the unit makes the second
    point exactly z times its adjoint. -/
theorem ex_read (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) :
    ∃ k, Adjoint (Links K) e f z k ∧ Times (Links K) e f z k b := by
  obtain ⟨k,ke⟩ := g.2.1.2.1 e
  have l := mi_lift r g
  have zk := mi_adjoint r l ez ke
  have h := script_sign_linked_read r (linked_reverse l.swap) (a:=k) ke
  exact ⟨k,zk,(geometry r).2.2.1 (scaled_value r.spine zk.radial (h.2.2 _ _ bz))⟩

/-- The converse realizes a prescribed norm with no selection of
    representatives of all rows. -/
theorem ex_draw (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b) :
    ∃ U V z, sc_pair (Links K) U V ∧ U e z ∧ V b z := by
  obtain ⟨z,k,zk,zb⟩ := sb
  have nz := (diagonal_live r.spine (line_pair r.spine zk.radial zk zb)).mpr nb
  obtain ⟨V,l⟩ := script_sign_linked_scale r zk.radial nz
  have g := sc_basic (rl_old r l)
  have ez := ordered_central_mark r.spine zk.radial
  obtain ⟨w,wz⟩ := g.2.1.2.1 z
  obtain ⟨j,zj,zw⟩ := ex_read r g ez wz
  have eq := adjoint_unique r.spine zj zk
  subst j
  exact ⟨_,V,z,g,ez,r.spine.incidence.rays.single zw zb ▸ wz⟩

/-- The contribution of a common motion has unit norm. -/
theorem ex_unit (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) (s : sc_pair (Links K) D D) (ba : D b a) :
    SquareValue (Links K) e f b ∧
      ∃ d, D e d ∧ UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a := by
  have sb : SquareValue (Links K) e f b := ⟨z,ex_read r g ez bz⟩
  obtain ⟨d,ed⟩ := s.1.1 e
  obtain ⟨ud,sc⟩ := ordered_central_read r ((mi_central r).mp s) ed
  exact ⟨sb,d,ed,ud,scaled_value r.spine (norm_square_fixed r.spine sb).1 (sc _ _ ba)⟩

#print axioms ex_read
#print axioms ex_draw
#print axioms ex_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
