import NativeHomogeneousBase

/-! A diagonal pair of inverse left factors is a composition of elementary shears. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


theorem balance_along (p : Spine Q e f o)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) (gu : Grid Q e f u v z)
    (kc : Times Q e f k c r) (kd : Times Q e f k d s)
    (ar : Plus Q e f a r u) (bs : Plus Q e f b s v) : AlongColumn Q e x y z := by
  obtain ⟨w,gw⟩ := p.incidence.make p.moves (product_axis kc) (product_axis kd)
  exact ⟨k,w,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes kc).1,_,_,_,_,gy,kc,kd,gw⟩,
    (p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gx,gw,ar,bs,gu⟩⟩

/- Three shears carry the starting columns to the negative of the
second scaled column and the first scaled column, in that order. -/
theorem balance_turn (p : Spine Q e f o)
    (ka : Times Q e f k a c) (ld : Times Q e f l b d)
    (kl : Times Q e f k l e) (lk : Times Q e f l k e)
    (gx : Grid Q e f a o x) (gy : Grid Q e f o b y)
    (gu : Grid Q e f c o u) (gv : Grid Q e f o n v)
    (neg : Plus Q e f d n o) (h : ShearTest Q e S) : S x y ↔ S v u := by
  have ops := Seed.moves p.incidence p.moves
  have rk := (product_axes ka).1
  have ko := p.times_zero_right rk
  obtain ⟨w,gw⟩ := p.incidence.make p.moves gu.1 gy.2.1
  obtain ⟨_,kn⟩ := p.product rk gv.2.1
  have first := balance_along p gy gx gw ka ko
    (ops.commute p.origin (ops.plus_zero gu.1 p.origin)) (ops.plus_zero gy.2.1 p.origin)
  have second := balance_along p gv gw gx (p.inverse_undo lk ka) ld
    (ops.commute p.origin (ops.plus_zero gx.1 p.origin)) (ops.commute p.origin neg)
  have third := balance_along p gw gv gu ko kn (ops.plus_zero gu.1 p.origin)
    (p.left_dist neg (p.inverse_undo kl ld) kn ko)
  exact ⟨fun s => h.right third (h.left (column_reverse p second) (h.right first s)),
    fun s => h.right (column_reverse p first) (h.left second (h.right (column_reverse p third) s))⟩

theorem panel_balance (p : Spine Q e f o) (ka : Times Q e f k a c)
    (ld : Times Q e f l b d) (kl : Times Q e f k l e) (lk : Times Q e f l k e) :
    PanelMove Q e f o a b c d := by
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have gx := p.row_zero (product_axes ka).2
  have gu := p.row_zero (product_axis ka)
  obtain ⟨_,gy⟩ := p.incidence.make p.moves ro (product_axes ld).2
  obtain ⟨_,gv⟩ := p.incidence.make p.moves ro (product_axis ld)
  obtain ⟨_,neg⟩ := ops.solve p.origin (product_axis ld) ro
  obtain ⟨_,gn⟩ := p.incidence.make p.moves ro
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have ee := p.unit_left (show Radial Q e e from .inl rfl)
  refine ⟨_,_,_,_,gx,gy,gu,gv,fun _ h s => ?_⟩
  exact (balance_turn p (p.unit_left gu.1) (p.unit_left gv.2.1) ee ee gu gv gu gn neg h).mpr
    ((balance_turn p ka ld kl lk gx gy gu gn neg h).mp s)

#print axioms balance_along
#print axioms balance_turn
#print axioms panel_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
