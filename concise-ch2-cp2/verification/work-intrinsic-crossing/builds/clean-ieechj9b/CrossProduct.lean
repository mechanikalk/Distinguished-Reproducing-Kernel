import CrossSquare
import CrossPolarize

/- Polarization on the recovered axis. The output itself is tested,
   so no division by two or global choice of representatives occurs. -/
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

def CrossMul (Q : X → X → Prop) (e f x y z : X) :=
  ∃ a u v b w t, CrossAdd Q e f x y a ∧ CrossSquare Q e f x u ∧ CrossSquare Q e f y v ∧
    CrossSquare Q e f a b ∧ CrossAdd Q e f u v w ∧ CrossAdd Q e f z z t ∧ CrossAdd Q e f w t b

theorem CrossMul.sound (h : Three Q e f i) (g : CrossMul Q e f x y z) : Times Q e f x y z := by
  obtain ⟨_,_,_,_,_,_,add,xx,yy,aa,uv,dbl,done⟩ := g
  exact (cross_polarize h (add.sound h) (xx.sound h) (yy.sound h) (aa.sound h)
    (uv.sound h) (dbl.sound h)).mpr (done.sound h)

theorem cross_mul_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossMul Q e f x y z ↔ Times Q e f x y z := by
  refine ⟨CrossMul.sound h,?_⟩
  intro xy
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨rx,ry⟩ := product_axes xy
  obtain ⟨_,add⟩ := p.sum_exists ho rx ry
  obtain ⟨_,xx⟩ := p.product_exists r pr rx rx
  obtain ⟨_,yy⟩ := p.product_exists r pr ry ry
  obtain ⟨_,aa⟩ := p.product_exists r pr add.1 add.1
  obtain ⟨_,uv⟩ := p.sum_exists ho (product_axis xx) (product_axis yy)
  obtain ⟨_,dbl⟩ := p.sum_exists ho (product_axis xy) (product_axis xy)
  have done := (cross_polarize h add xx yy aa uv dbl).mp xy
  exact ⟨_,_,_,_,_,_,(cross_add_iff h sw).mpr add,(cross_square_iff h sw).mpr xx,
    (cross_square_iff h sw).mpr yy,(cross_square_iff h sw).mpr aa,(cross_add_iff h sw).mpr uv,
    (cross_add_iff h sw).mpr dbl,(cross_add_iff h sw).mpr done⟩

theorem cross_inverse (h : Three Q e f i) (sw : Sweep Q e) (rx : Radial Q e x) :
    (¬ Origin Q x ↔ ∃ y, CrossMul Q e f x y e) ∧
    (¬ Origin Q x → ∃ y, ¬ Origin Q y ∧ CrossMul Q e f x y e ∧ CrossMul Q e f y x e ∧
      ∀ z, CrossMul Q e f x z e ∨ CrossMul Q e f z x e → z=y) := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨⟨fun nx => ?_,?_⟩,?_⟩
  · obtain ⟨_,_,_,inv,_⟩ := p.right_inverse r pr rx nx
    exact ⟨_,(cross_mul_iff h sw).mpr inv⟩
  · rintro ⟨_,g⟩
    exact ((p.product_nonzero r pr (g.sound h)).mp (p.unit_from_reflection r)).1
  intro nx
  obtain ⟨y,_,ny,inv,one⟩ := p.right_inverse r pr rx nx
  exact ⟨y,ny,(cross_mul_iff h sw).mpr inv,(cross_mul_iff h sw).mpr (h.drawing_comm inv),
    fun z d => one z (d.elim (fun a => a.sound h) (fun a => h.drawing_comm (a.sound h)))⟩

#print axioms CrossMul
#print axioms CrossMul.sound
#print axioms cross_mul_iff
#print axioms cross_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
