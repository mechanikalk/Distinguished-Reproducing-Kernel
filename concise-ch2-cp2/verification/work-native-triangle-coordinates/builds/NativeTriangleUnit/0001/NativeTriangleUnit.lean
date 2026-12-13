import NativeTriangleUnitNormal

/-! If a fixed scalar is added to a skew scalar, the resulting scalar
and its adjoint sum to twice the fixed scalar. Commutation with this
sum forces commutation with its half. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem normal_mixed (p : Spine Q e f o)
    (normal : ∀ {u v}, Adjoint Q e f u v → CommutesAt Q e f u v) :
    MixedCommute Q e f o := by
  intro a x y ha ax zero
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,u⟩ := ops.sum_exists p.origin ha.radial ax.radial
  obtain ⟨_,v⟩ := ops.sum_exists p.origin ha.radial ax.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin ha.radial ha.radial
  have trace := p.plus_medial u v double zero (ops.plus_zero double.1 p.origin)
  obtain ⟨_,uu⟩ := p.product u.1 u.1
  have total := skew_sum p trace ⟨_,uu,uu⟩ (normal (ha.add p ax u v))
  obtain ⟨_,ua,au⟩ := skew_halve p u.1 double total
  obtain ⟨_,aa⟩ := p.product ha.radial ha.radial
  exact commute_remainder p u ⟨_,aa,aa⟩ ⟨_,au,ua⟩

theorem unit_reciprocity (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    UnitReciprocity A Q e ↔ SymmetricLabels A := by
  refine ⟨fun k => (symmetric_iff h vA).mpr ?_,fun s _ _ _ r => s _ _ _ r⟩
  apply mixed_norms h.spine
  apply normal_mixed h.spine
  intro x y adj
  obtain ⟨_,_,m,_⟩ := h.arithmetic.values x e
  apply (unit_normal_iff h vA adj).mp
  have label : ∃ z, A x e z := by
    rcases vA with l|l
    · exact ⟨_,(l _ _ _).mpr ⟨_,m⟩⟩
    exact ⟨_,(l _ _ _).mpr ⟨_,m⟩⟩
  obtain ⟨_,r⟩ := label
  exact ⟨_,r,k adj.radial r⟩

#print axioms normal_mixed
#print axioms unit_reciprocity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
