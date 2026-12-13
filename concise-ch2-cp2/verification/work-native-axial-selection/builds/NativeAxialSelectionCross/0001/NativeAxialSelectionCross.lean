import NativeIntrinsicTestDual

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

/-! It suffices to compare labels in one order on the two marked rays.
The representatives used on the second ray need only share a grid row. -/

def CrossLabels (A : X → X → X → Prop) (Q : X → X → Prop) (e f : X) :=
  ∀ {x y z}, Radial Q e x → Radial Q f y → A x y z → A y x z

theorem cross_order (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : CrossLabels A Q e f) (rx : Radial Q e x) (ry : Radial Q f y)
    (g : Projective.pairing Q e x y o)
    (hx : Projective.form Q e true x x a) (hy : Projective.form Q e true y y b)
    (ab : Times Q e f a b z) : Times Q e f b a z := by
  have p := h.spine
  obtain ⟨q,t,j,_,_⟩ := h.arithmetic.values x y
  obtain ⟨_,k⟩ := (graph_local h vA).1 x y
  obtain ⟨_,ba⟩ := p.product (product_axes ab).2 (product_axes ab).1
  have fwd := (zero_spread p h.anchor g hx hy ab (t:=t)).mp
    ⟨q,(h.arithmetic.compact _ _ _ _).mp j⟩
  have rev := (zero_spread p h.anchor (square_zero_flip p g) hy hx ba).mp
    (shared_ratio h vA j k (s rx ry k))
  have nt := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr fwd) p.unit).2
  exact p.cancel_right nt rev fwd ▸ ba

theorem cross_norms (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : CrossLabels A Q e f) : NormsCommute Q e f := by
  intro a b c d u w z ca cb au bw uw
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have gx := p.row_zero ca.radial
  obtain ⟨t,_,_,low,k,r,co,rr,br,tr⟩ := p.incidence.make p.moves ro cb.radial
  obtain ⟨y,ry,row⟩ := (p.vertical t).mp low
  have gy : Grid Q e f o b y := ⟨ro,cb.radial,
    link low (fun l _ => (row l).symm),k,r,co,rr,br,link (fun l _ => row l) tr⟩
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
  have ji := cross_order h vA s ca.radial ry xy hx hy ij
  obtain ⟨_,wi⟩ := p.product yy.1 iu.1
  have iw := commute_remove_unit p jw ji ij wi
  exact commute_remove_unit p iu iw wi uw

theorem cross_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    CrossLabels A Q e f ↔ SymmetricLabels A :=
  ⟨fun s => (symmetric_iff h vA).mpr (norms_central h.spine (cross_norms h vA s)),
    fun s _ _ _ _ _ k => s _ _ _ k⟩

#print axioms CrossLabels
#print axioms cross_order
#print axioms cross_norms
#print axioms cross_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
