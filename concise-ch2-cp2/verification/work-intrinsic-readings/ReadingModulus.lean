import ReadingChannel
import ReadingTrace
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
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The squared tolerance for the sum of the two displacements is
   four times the initial tolerance. Scaling the trace by one half
   cancels that factor exactly. -/
theorem reading_ball (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (ht : Flow.Positive Q e t)
    (xa : Reading A x a) (yb : Reading A y b) (xy : Flow.Ball Q e x y t) :
    Flow.Ball Q e a b t := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,ax,sx,aa⟩ := (reading_iff h g).mp xa
  obtain ⟨_,_,ay,sy,bb⟩ := (reading_iff h g).mp yb
  have uv := star_ball m₀ ht xy (adjoint_conjugate p h.anchor ax)
    (adjoint_conjugate p h.anchor ay)
  obtain ⟨_,dx,bx⟩ := (Continuity.ball_iff m₀ ay.radial ht).mp xy
  obtain ⟨_,du,bu⟩ := (Continuity.ball_iff m₀ ay.1 ht).mp uv
  obtain ⟨_,ds⟩ := ops.sum_exists p.origin ((m₀.panel.plus_iff _ _ _).mpr dx).2.1
    ((m₀.panel.plus_iff _ _ _).mpr du).2.1
  have rt := pos_axis m₀ ht
  obtain ⟨_,twice⟩ := ops.sum_exists p.origin rt rt
  obtain ⟨_,four⟩ := ops.sum_exists p.origin twice.1 twice.1
  have total := bound_sum m₀ bx bu ds twice four
  obtain ⟨_,pk,half⟩ := pos_half m₀ (pos_unit m₀)
  have rk := pos_axis m₀ pk
  obtain ⟨_,sq⟩ := p.product rk rk
  have small := bound_exact m₀ ⟨_,sr_fixed m₀ (.inr (.inl pk)),sq⟩
  have cancel := p.associate sq (half_product p half four) (half_product p half twice)
  obtain ⟨_,kd⟩ := p.product rk ds.1
  have delta := p.plus_medial sy ds dx du sx
  exact ball_from m₀ (p.left_dist delta (half_product p half bb) kd (half_product p half aa))
    (bound_mul m₀ small total kd cancel)

theorem reading_modulus (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (ht : Flow.Positive Q e t) :
    ∃ r, Flow.Positive Q e r ∧ ∀ {x y a b}, Reading A x a → Reading A y b →
      Flow.Ball Q e x y r → Flow.Ball Q e a b t :=
  ⟨t,ht,fun {_ _ _ _} => reading_ball h g m₀ ht⟩

#print axioms reading_ball
#print axioms reading_modulus

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
