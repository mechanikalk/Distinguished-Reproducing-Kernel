import ProbePack

/- The two packed halves of a signed coordinate share an offset.
   Clearing their common denominator and subtracting cancels it. -/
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

namespace Probes
open NativeIncidenceDiagram (IntegerReading)

theorem unpack_literal (h : Three Q e f i) (j : Int) (k : Nat)
    (hx : Numeral Q e f (k + (integer_pair (.lit j)).1) x)
    (hy : Numeral Q e f (k + (integer_pair (.lit j)).2) y)
    (sub : Plus Q e f y z x) : IntegerReading Q e f j z := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,lit⟩ := CodeDraw.literal h j
  obtain ⟨_,_,pos,neg,sign⟩ := PairReading.read h (t:=.lit j) lit
  obtain ⟨_,offset⟩ := CodeDraw.number h k
  obtain ⟨_,nx,px⟩ := PairReading.numeral_add h offset pos
  obtain ⟨_,ny,py⟩ := PairReading.numeral_add h offset neg
  obtain rfl := m.numeral_single ho nx hx
  obtain rfl := m.numeral_single ho ny hy
  have add := m.regroup r pr h.no_box (m.commute ho sign) (m.commute ho py) (m.commute ho px)
  exact m.cancel ho (m.commute ho add) sub ▸ lit

theorem unpack_component (h : Three Q e f i) {M n : Nat} (p : 0 < M) (q : 0 < n) (j : Int)
    (scale : Numeral Q e f (4*M) s) (den : Numeral Q e f n d)
    (ex : PointEncoded Q e f i (pack M (integer_pair (.lit j)).1 n p q).code x)
    (ey : PointEncoded Q e f i (pack M (integer_pair (.lit j)).2 n p q).code y)
    (sub : Plus Q e f y a x) (mul : Times Q e f s a u) :
    ∃ v, IntegerReading Q e f j v ∧ Times Q e f d u v := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,ds,sd⟩ := PairReading.numeral_mul h scale den
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 3) p) q
  obtain ⟨_,_,nx,dx⟩ := Seed.Root.fraction h pos ds ex
  obtain ⟨_,_,ny,dy⟩ := Seed.Root.fraction h pos ds ey
  obtain ⟨_,da⟩ := m.product_exists r pr (product_axis sd) (product_axes mul).2
  obtain ⟨_,du⟩ := m.product_exists r pr (numeral_radial den) (product_axis mul)
  have eq := m.mul_assoc r pr h.no_box (h.drawing_comm sd) mul da du
  have clear := m.left_dist r pr h.no_box sub dy da dx
  exact ⟨_,unpack_literal h j ((2*M)*n) nx ny clear,eq.symm ▸ du⟩

theorem unpack (h : Three Q e f i) {M : Nat} (p : 0 < M) {c : GaussianCode}
    {x1 x2 y1 y2 : X} (scale : Numeral Q e f (4*M) s)
    (ex1 : PointEncoded Q e f i (pack M (integer_pair (.lit c.re)).1 c.den.succ p (Nat.succ_pos _)).code x1)
    (ex2 : PointEncoded Q e f i (pack M (integer_pair (.lit c.re)).2 c.den.succ p (Nat.succ_pos _)).code x2)
    (ey1 : PointEncoded Q e f i (pack M (integer_pair (.lit c.im)).1 c.den.succ p (Nat.succ_pos _)).code y1)
    (ey2 : PointEncoded Q e f i (pack M (integer_pair (.lit c.im)).2 c.den.succ p (Nat.succ_pos _)).code y2)
    (subx : Plus Q e f x2 a x1) (suby : Plus Q e f y2 b y1)
    (re : Times Q e f s a u) (im : Times Q e f s b v)
    (imag : Times Q e f i v w) (sum : Plus Q e f u w z) : PointEncoded Q e f i c z := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,den⟩ := CodeDraw.number h c.den.succ
  obtain ⟨_,rx,du⟩ := unpack_component h p (Nat.succ_pos _) c.re scale den ex1 ex2 subx re
  obtain ⟨_,ry,dv⟩ := unpack_component h p (Nat.succ_pos _) c.im scale den ey1 ey2 suby im
  obtain ⟨_,dw⟩ := m.product_exists r pr (numeral_radial den) (product_axis imag)
  obtain ⟨_,iy⟩ := m.product_exists r pr (product_axes imag).1 (product_axis dv)
  have eq := m.mul_assoc r pr h.no_box dv (h.drawing_comm imag) (h.drawing_comm iy) dw
  obtain ⟨_,dz⟩ := m.product_exists r pr (numeral_radial den) sum.1
  exact encode_multiplied h rx ry den (eq ▸ iy) (m.left_dist r pr h.no_box sum du dw dz) dz

#print axioms unpack_literal
#print axioms unpack_component
#print axioms unpack
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
