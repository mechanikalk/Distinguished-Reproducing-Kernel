import NativeAxialSelectionCayley
import NativeAxialSelectionIsometry
import NativeAxialSelectionSplit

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

/-! Radial label invariance gives commutation with norms along each skew
direction. Extract the doubled trace of a fixed scalar and cancel two. -/

theorem radial_skew_norm (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : RadialLabels A Q e o) (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o)
    (ab : Adjoint Q e f a b) (mul : Times Q e f a b z) :
    CommutesAt Q e f x z := by
  have unit {i j} (ij : Adjoint Q e f i j) (u : Times Q e f i j e) :
      CommutesAt Q e f z i := by
    obtain ⟨_,iz,zi⟩ := unit_norm_commute h vA s ij u ab mul
    exact ⟨_,zi,iz⟩
  obtain ⟨_,zx,xz⟩ := skew_commute h.spine (product_axis mul) unit ax xy
  exact ⟨_,xz,zx⟩

theorem radial_mixed (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : RadialLabels A Q e o) (ha : Adjoint Q e f a a)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o) : CommutesAt Q e f a x := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,aa⟩ := p.product ha.radial ha.radial
  obtain ⟨_,en⟩ := ops.sum_exists p.origin re (product_axis aa)
  obtain ⟨_,ea⟩ := ops.sum_exists p.origin re ha.radial
  obtain ⟨_,twice⟩ := ops.sum_exists p.origin ha.radial ha.radial
  obtain ⟨_,w⟩ := p.product ea.1 ha.radial
  obtain ⟨_,sq⟩ := p.product ea.1 ea.1
  have na := ops.commute p.origin (p.right_dist ea (p.unit_left ha.radial) aa w)
  have total := p.plus_medial en twice ea na (p.left_dist ea (p.unit_right ea.1) w sq)
  have one : CommutesAt Q e f x e := ⟨_,p.unit_right ax.radial,p.unit_left ax.radial⟩
  have base := skew_sum p en one (radial_skew_norm h vA s ax xy ha aa)
  have full := radial_skew_norm h vA s ax xy ((adjoint_unit p).add p ha ea ea) sq
  obtain ⟨_,xa,va⟩ := skew_halve p ax.radial twice (commute_remainder p total base full)
  exact ⟨_,va,xa⟩

#print axioms radial_skew_norm
#print axioms radial_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
