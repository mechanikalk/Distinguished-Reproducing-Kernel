import AlignLimits
import AlignCofinal
import AlignTransport

/- Uniqueness is extensional on rows. Both signs use exactly the same
   correspondence without function extensionality or choice. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

open NativeIncidenceDiagram (MetricDomain Quadrance Spread)

theorem full_comparison (a : Basis.Full Q e f i) (b : Basis.Full R l m j') :
    Profile.Compares Q e f i R l m j' (EndpointGrid Q e f i R l m j') := by
  have h := a.intrinsic.inputs
  have k := b.intrinsic.inputs
  have d : EndpointIncidence Q e f i R l m j' := swept_incidence h k (full_sweep a) (full_sweep b)
  exact EndpointIncidence.compare d h k (full_receives a k) (full_receives b h)

theorem comparison_exact (h : Three Q e f i) (k : Three R l m j') {G : X → Y → Prop}
    (g : Profile.Compares Q e f i R l m j' G) (x : X) (p : Y) :
    EndpointGrid Q e f i R l m j' x p ↔ ∃ q, G x q ∧ SameRow R q p :=
  (endpoint_grid_exact h k ((Profile.comparison_iff h k).mp ⟨_,g⟩)).trans (g.exact h k x p)

theorem full_rigidity (a : Basis.Full Q e f i) (b : Basis.Full R l m j') :
    let G := EndpointGrid Q e f i R l m j'
    Profile.Compares Q e f i R l m j' G ∧
    (∀ H, Profile.Compares Q e f i R l m j' H →
      ∀ x p, G x p ↔ ∃ q, H x q ∧ SameRow R q p) ∧
    ∀ x y p q, G x p → G y q → ∀ sign,
      (MetricDomain Q e f sign x y ↔ MetricDomain R l m sign p q) ∧
      ∀ z t, G z t →
        (Dual Q e sign x y z ↔ Dual R l sign p q t) ∧
        (Quadrance Q e f sign x y z ↔ Quadrance R l m sign p q t) ∧
        (Spread Q e f sign x y z ↔ Spread R l m sign p q t) := by
  have h := a.intrinsic.inputs
  have k := b.intrinsic.inputs
  have g := full_comparison a b
  exact ⟨g,fun _ u => comparison_exact h k u,
    fun _ _ _ _ xp yq s => ⟨transfer_domain_all h k g xp yq s,fun _ _ zt =>
      ⟨transfer_signed_all h k g xp yq zt s,transfer_quadrance_all h k g xp yq zt s,
        transfer_spread_all h k g xp yq zt s⟩⟩⟩

theorem cofinal_comparison (h : Three Q e f i) (k : Three R l m j')
    (a : Flow.Sample Q e f i) (b : Flow.Sample R l m j') :
    Profile.Compares Q e f i R l m j' (EndpointGrid Q e f i R l m j') :=
  full_comparison (cofinal_full h a) (cofinal_full k b)

theorem full_kernel (a : Basis.Full Q e f i) :
    WholeComparison (Dual Q e true) ∧ RealizesKernel Q e f i (Dual Q e true) := by
  have h := a.intrinsic.inputs
  have r : RealizesKernel Q e f i (Dual Q e true) :=
    ⟨h,(panel_of_three h).dual_iff true⟩
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  exact ⟨comparison_one.mpr ⟨_,_,_,(realized_iff r).mpr ⟨ho,full_sweep a⟩⟩,r⟩

#print axioms full_comparison
#print axioms comparison_exact
#print axioms full_rigidity
#print axioms cofinal_comparison
#print axioms full_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
