import NativeAntipodeAxial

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

/- Removing the unit summand from one of two commuting elements. -/
theorem commute_remove_unit (p : Spine Q e f o) (step : Plus Q e f e x a)
    (ab : Times Q e f a b z) (ba : Times Q e f b a z)
    (xb : Times Q e f x b w) : Times Q e f b x w := by
  have rb := (product_axes ab).2
  obtain ⟨_,bx⟩ := p.product rb (product_axes xb).1
  have l := p.right_dist step (p.unit_left rb) xb ab
  have r := p.left_dist step (p.unit_right rb) bx ba
  exact (Seed.moves p.incidence p.moves).cancel p.origin r l ▸ bx

/- The two orthogonal axes supply the diagonal factors with either norm
in either slot. Scalar multiplication need not commute. -/
theorem missing_norms (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (m : SingleMissing A) : NormsCommute Q e f := by
  intro a b c d u w z ca cb au bw uw
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have gx := p.row_zero ca.radial
  obtain ⟨y,gy⟩ := p.incidence.make p.moves ro cb.radial
  have zo := adjoint_zero p
  have zz := p.times_zero_left ro
  have xx := pair_grid p gx gx ca zo au zz (ops.plus_zero (product_axis au) p.origin)
  have yy := pair_grid p gy gy zo cb zz bw
    (ops.commute p.origin (ops.plus_zero (product_axis bw) p.origin))
  have xy := pair_grid p gx gy zo cb (p.times_zero_right ca.radial)
    (p.times_zero_left cb.1) (ops.plus_zero ro p.origin)
  obtain ⟨i,iu⟩ := ops.sum_exists p.origin (.inl rfl) xx.1
  obtain ⟨j,jw⟩ := ops.sum_exists p.origin (.inl rfl) yy.1
  have add := p.incidence.projective_plus p.moves
  have hx : Projective.form Q e true a a i := ⟨u,xx,(add _ _ _).mpr iu⟩
  have hy : Projective.form Q e true y y j := ⟨w,yy,(add _ _ _).mpr jw⟩
  obtain ⟨_,ij⟩ := p.product iu.1 jw.1
  have ji := orthogonal_commute h v m xy hx hy ij
  obtain ⟨_,wi⟩ := p.product yy.1 iu.1
  have iw := commute_remove_unit p jw ji ij wi
  exact commute_remove_unit p iu iw wi uw

#print axioms commute_remove_unit
#print axioms missing_norms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
