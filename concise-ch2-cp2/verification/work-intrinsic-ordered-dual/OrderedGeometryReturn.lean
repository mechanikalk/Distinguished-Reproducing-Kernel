import OrderedGeometryDouble

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- Read both homogeneous product laws back on the returning point
    table. The chart regions, domains, signed labels, measurements,
    and unpowered pairings are preserved with the original labels. -/
theorem ordered_geometry_return (r : ReturnsAt K e f o) {d : Rc × Rc → Rc × Rc}
    (good : ordered_products r.spine d) :
    let Q := Links K
    let T := ordered_geometry_image r.spine d
    let U := fun x y t => ∃ a b, T x a ∧ T y b ∧ K a b t
    Transport K T ∧ Transport (Projective.pairing Q e) T ∧
    Transport (SideQuadrance Q e) T ∧ Transport (RaySpread Q e) T ∧
    (∀ x u, T x u → SameRegion Q Q x u) ∧
    (∀ sign : Bool, Transport (Projective.form Q e sign) T ∧
      Transport (Dual Q e sign) T ∧ Transport (Projective.kernel Q e sign) T ∧
      (∀ x y a b, T x a → T y b → (Projective.domain Q e sign x y ↔ Projective.domain Q e sign a b)) ∧
      (∀ x y a b q t, T x a → T y b →
        (Projective.metric Q e sign x y q t ↔ Projective.metric Q e sign a b q t)) ∧
      Transport (Projective.quadrance Q e sign) T ∧ Transport (Projective.spread Q e sign) T) ∧
    T o o ∧ WholeComparison U ∧ Expands K U := by
  intro Q T U
  have tr := (ordered_geometry_to_rows r good).1.1
  have probes := (r.source.transport_probes T).mp tr
  obtain ⟨side,ray⟩ := ordered_geometry_rays r tr
  obtain ⟨whole,grow,oo⟩ := FrameJoint.collected_motion r tr.1
    (fun _ _ _ _ z xu yv => tr.2.2 xu yv z)
  refine ⟨tr,⟨tr.1,tr.2.1,?_⟩,side,ray,fun _ _ => regions_transport tr,?_,oo,whole,grow⟩
  · intro x y a b xa yb
    exact probe_pair r.spine (probes.2.2 xa yb)
  intro sign
  obtain ⟨dual,kernel⟩ := ordered_geometry_dual r tr sign
  exact ⟨ordered_geometry_form r tr sign,dual,kernel,ordered_geometry_metrics r tr sign⟩

/-- For scalar directions, two actual images and one compact zero
    suffice to recover all signed comparisons and centrality. -/
theorem ordered_geometry_from_zero (r : ReturnsAt K e f o)
    (eu : ordered_geometry_action r.spine A e u) (ut : ordered_geometry_action r.spine A u t)
    (hit : K e t o) :
    let Q := Links K
    let T := ordered_geometry_action r.spine A
    ordered_phase r.spine A ∧ ordered_products r.spine (ordered_scale r.spine A) ∧
    CentralMotion K T ∧ SquaresTo K T (HalfTurn Q) ∧
    (∀ sign, Transport (Dual Q e sign) T ∧ Transport (Projective.quadrance Q e sign) T ∧
      Transport (Projective.spread Q e sign) T) ∧ CentreRoots K := by
  intro Q T
  have ph := (ordered_geometry_double_pole r A).mpr ⟨u,t,eu,ut,hit⟩
  have good := (ordered_geometry_scalar_products r A).mpr ⟨u,t,eu,ut,hit⟩
  have tr := ordered_geometry_phase_motion r ph
  obtain ⟨central,sq,_⟩ := ordered_geometry_phase_turn r ph
  exact ⟨ph,good,central,sq,
    fun sign => ⟨(ordered_geometry_dual r tr sign).1,(ordered_geometry_metrics r tr sign).2.2⟩,
    (ordered_phase_iff r).mpr ⟨A,ph⟩⟩

#print axioms ordered_geometry_return
#print axioms ordered_geometry_from_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
