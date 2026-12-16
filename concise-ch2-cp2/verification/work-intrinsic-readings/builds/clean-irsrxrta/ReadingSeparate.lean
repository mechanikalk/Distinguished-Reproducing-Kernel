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

/- Taking a half trace leaves the still graph at the origin unchanged.
   Hence any small input has a small fixed component. -/
theorem trace_small (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (m₀ : Mobile Q e f i) (sx : Continuity.Small Q e f x) (tr : HalfTrace Q e f x a) :
    Continuity.Small Q e f a := by
  have p := h.spine
  have fx : Continuity.Finite Q e f x := ⟨e,pos_unit m₀,sx e (pos_unit m₀)⟩
  have endX := (still_end_iff m₀ p.origin).mpr sx
  have endA := trace_end h ab m₀ endX fx tr
  have oo := m₀.panel.moves.plus_zero (zero_axis p.origin) p.origin
  have tr0 : HalfTrace Q e f o o := ⟨o,o,adjoint_zero p,oo,oo⟩
  apply (still_end_iff m₀ p.origin).mp
  intro t pt
  apply tail_map (at_end endA pt)
  rintro n mn tail u ⟨_,rfl⟩
  exact tail u ⟨u,⟨mn,rfl⟩,tr0⟩

theorem rotate_small (h : FactorGeometry Q e f o) (m₀ : Mobile Q e f i)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (sx : Continuity.Small Q e f x) (xj : Times Q e f x j y) :
    Continuity.Small Q e f y := by
  have nj : NormGraph Q e f j e :=
    ⟨i,adjoint_conjugate h.spine h.anchor (ai.reverse h.spine),ij⟩
  intro t pt
  exact bound_mul m₀ (sx t pt) (bound_exact m₀ nj) xj (h.spine.unit_right (pos_axis m₀ pt))

/- The two half traces, before and after a quarter turn, determine the
   scalar. Separation on the fixed axis thus suffices on the entire ray. -/
theorem fixed_separation (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (m₀ : Mobile Q e f i) (phase : AxialPhase Q e f o i)
    (one : ∀ x, Adjoint Q e f x x → Continuity.Small Q e f x → x=o) :
    Continuity.Separated Q e f := by
  have p := h.spine
  have zero {z : X} (sz : Continuity.Small Q e f z) : HalfTrace Q e f z o := by
    have fz : Continuity.Finite Q e f z := ⟨e,pos_unit m₀,sz e (pos_unit m₀)⟩
    obtain ⟨a,tr⟩ := trace_exists p (finite_axis fz)
    exact one a (tr.fixed p) (trace_small h ab m₀ sz tr) ▸ tr
  intro x sx
  obtain ⟨j,ai,ij,sum⟩ := phase
  have tx := zero sx
  have fx : Continuity.Finite Q e f x := ⟨e,pos_unit m₀,sx e (pos_unit m₀)⟩
  obtain ⟨y,xj⟩ := p.product (finite_axis fx) ai.1
  have ty := zero (rotate_small h m₀ ai ij sx xj)
  have d := (Cartesian.components p ab ai ij sum xj).mpr ⟨tx,ty⟩
  have oo := m₀.panel.moves.plus_zero (zero_axis p.origin) p.origin
  have z : Cartesian Q e f i o o o :=
    ⟨adjoint_zero p,adjoint_zero p,o,p.times_zero_right ai.radial,oo⟩
  exact (d.single p z).symm ▸ p.origin

#print axioms trace_small
#print axioms rotate_small
#print axioms fixed_separation

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

