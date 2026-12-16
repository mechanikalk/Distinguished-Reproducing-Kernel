import NativeIntrinsicTestDual

/-! Central norms force central traces. A central scalar moved by its adjoint then forces commutativity by cancellation of their difference. -/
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

def ScalarCentre (Q : X → X → Prop) (e f a : X) :=
  ∀ {x z}, Times Q e f a x z → Times Q e f x a z

theorem ScalarCentre.at_point (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (ra : Radial Q e a) (rx : Radial Q e x) : CommutesAt Q e f x a := by
  obtain ⟨_,ax⟩ := p.product ra rx
  exact ⟨_,h ax,ax⟩

theorem centre_remainder (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f c) (s : Plus Q e f a b c) : ScalarCentre Q e f b := by
  intro x z bx
  have rx := (product_axes bx).2
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr s).1
  obtain ⟨_,xb,bx'⟩ := commute_remainder p s (h.at_point p ra rx) (k.at_point p s.1 rx)
  exact p.incidence.rays.single bx' bx ▸ xb

theorem centre_sum (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f b) (s : Plus Q e f a b c) : ScalarCentre Q e f c := by
  intro x z cx
  have rx := (product_axes cx).2
  obtain ⟨ra,rb,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr s
  obtain ⟨_,ax⟩ := p.product ra rx
  obtain ⟨_,bx⟩ := p.product rb rx
  obtain ⟨_,xc⟩ := p.product rx s.1
  exact p.incidence.single p.moves (p.left_dist s (h ax) (k bx) xc)
    (p.right_dist s ax bx cx) ▸ xc

theorem centre_product (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f b) (t : Times Q e f a b c) : ScalarCentre Q e f c := by
  intro x z cx
  obtain ⟨_,bx⟩ := p.product (product_axes t).2 (product_axes cx).2
  obtain ⟨_,ax⟩ := p.product (product_axes t).1 (product_axes cx).2
  exact commute_reassociate p (h ax) t (p.associate ax (k bx)
    (commute_reassociate p t bx cx))

theorem centre_factor (p : Spine Q e f o) (na : ¬ Origin Q a)
    (h : ScalarCentre Q e f a) (k : ScalarCentre Q e f c)
    (t : Times Q e f a b c) : ScalarCentre Q e f b := by
  intro x z bx
  have rx := (product_axes bx).2
  obtain ⟨_,xb,bx'⟩ := commute_factor p na t (h.at_point p (product_axes t).1 rx)
    (k.at_point p (product_axis t) rx)
  exact p.incidence.rays.single bx' bx ▸ xb

theorem trace_centre (p : Spine Q e f o) (m : NormsCentral Q e f)
    (a : Adjoint Q e f x y) (s : Plus Q e f x y z) : ScalarCentre Q e f z := by
  have ops := Seed.moves p.incidence p.moves
  have ce : ScalarCentre Q e f e := by
    intro u v h
    have ru := (product_axes h).2
    exact p.incidence.rays.single (p.unit_left ru) h ▸ p.unit_right ru
  obtain ⟨_,xy⟩ := p.product a.radial a.1
  obtain ⟨_,en⟩ := ops.sum_exists p.origin (.inl rfl) (product_axis xy)
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin (.inl rfl) a.radial
  obtain ⟨_,ey⟩ := ops.sum_exists p.origin (.inl rfl) a.1
  obtain ⟨_,w⟩ := p.product ex.1 a.1
  obtain ⟨_,h⟩ := p.product ex.1 ey.1
  have ny := ops.commute p.origin (p.right_dist ex (p.unit_left a.1) xy w)
  have t := p.plus_medial en s ex ny (p.left_dist ey (p.unit_right ex.1) w h)
  intro _ _ mul
  exact centre_remainder p (centre_sum p ce (fun g => m a xy (product_axes g).2 g) en)
    (fun g => m ((adjoint_unit p).add p a ex ey) h (product_axes g).2 g) t mul

theorem centre_abelian (p : Spine Q e f o) (m : NormsCentral Q e f)
    (a : Adjoint Q e f i j) (ne : i≠j) (u : ScalarCentre Q e f i) : Abelian Q e f := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ij⟩ := ops.sum_exists p.origin a.radial a.1
  have v : ScalarCentre Q e f j := fun {_ _} h => centre_remainder p u (trace_centre p m a ij) ij h
  obtain ⟨d,jd⟩ := ops.solve p.origin a.1 a.radial
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr jd).2.1
  have nd : ¬ Origin Q d := by
    intro hd
    obtain rfl := p.pin hd
    exact ne (p.incidence.single p.moves jd (ops.plus_zero a.1 p.origin))
  have cd : ScalarCentre Q e f d := fun {_ _} h => centre_remainder p v u jd h
  intro x b z xb
  have rx := (product_axes xb).1
  obtain ⟨_,adj⟩ := adjoint_exists p rx
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx adj.1
  obtain ⟨_,jx⟩ := p.product a.1 rx
  obtain ⟨_,jy⟩ := p.product a.1 adj.1
  obtain ⟨_,jt⟩ := p.product a.1 tr.1
  obtain ⟨_,dx⟩ := p.product rd rx
  obtain ⟨_,ix⟩ := p.product a.radial rx
  obtain ⟨_,total⟩ := ops.sum_exists p.origin (product_axis ix) (product_axis jy)
  have diff := p.plus_medial (p.left_dist tr jx jy jt) (ops.plus_zero (product_axis dx) p.origin)
    (p.right_dist jd jx dx ix) (ops.plus_zero (product_axis jy) p.origin) total
  exact centre_factor p nd cd
    (centre_remainder p (centre_product p v (trace_centre p m adj tr) jt)
      (trace_centre p m (a.product p adj ix (v jy)) total) diff) dx xb

#print axioms ScalarCentre
#print axioms ScalarCentre.at_point
#print axioms centre_remainder
#print axioms centre_sum
#print axioms centre_product
#print axioms centre_factor
#print axioms trace_centre
#print axioms centre_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
