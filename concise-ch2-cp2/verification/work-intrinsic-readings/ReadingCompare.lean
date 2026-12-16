import ReadingFixed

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
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A nonzero fixed scalar meets its negative reciprocal. Both are
   self-readings, and a sign on either one gives a sign on the scalar. -/
theorem distinguished_sign (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i)
    (ds : ∀ {x}, Adjoint Q e f x x → Determines Q e x → ¬ ¬ NormSign Q e f x)
    (dist : Distinguishes Q e A) (ax : Adjoint Q e f x x) : ¬ ¬ NormSign Q e f x := by
  have p := h.spine
  intro no
  rcases p.split ax.1 with z | live
  · exact no (norm_zero p z)
  obtain ⟨d,k,op,ad,dk,hit⟩ := norm_mate p h.anchor m₀ ax live
  have ld := (live_factors p ((m₀.panel.times_iff _ _ _).mpr dk) p.unit).1
  obtain ⟨_,adj⟩ := adjoint_exists p (product_axes dk).2
  have ak : Adjoint Q e f k k := p.cancel_right ld (ad.inverse p adj dk) (ab dk) ▸ adj
  rcases dist x k ((reading_self_iff h g).mpr ax) ((reading_self_iff h g).mpr ak) hit with dx | dk'
  · exact ds ax dx no
  apply ds ak dk'
  rintro (sq | ⟨_,neg,sq⟩)
  · exact no (.inr ⟨_,op,square_inverse p (unit_central ab) sq (ab dk)⟩)
  exact no (.inl (square_inverse p (unit_central ab) sq
    (Direction.opposite_product m₀.panel neg (sr_opp_flip m₀ op) (ab dk))))

theorem distinguishes_comparable (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i)
    (ds : ∀ {x}, Adjoint Q e f x x → Determines Q e x → ¬ ¬ NormSign Q e f x) :
    Distinguishes Q e A → Comparable Q e A := by
  intro dist x y rx ry fail
  have ax := (reading_self_iff h g).mp rx
  have ay := (reading_self_iff h g).mp ry
  obtain ⟨_,sum⟩ := m₀.panel.moves.solve h.spine.origin ax.1 ay.1
  exact distinguished_sign h g ab m₀ ds dist (norm_fixed_gap h.spine ax ay sum)
    (fun sign => fail ((norm_compare_gap h.spine h.anchor m₀ sum).mpr sign))

#print axioms distinguished_sign
#print axioms distinguishes_comparable

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

