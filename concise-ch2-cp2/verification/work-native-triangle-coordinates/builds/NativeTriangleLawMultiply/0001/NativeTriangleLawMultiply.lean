import NativeTriangleLawSum

/-! The four products are grouped by distributivity and the medial law. Only the two coefficients of the first factor need to be central. -/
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


theorem Cartesian.phase_square (p : Spine Q e f o) (phase : AxialPhase Q e f o i)
    (ii : Times Q e f i i t) : Plus Q e f e t o := by
  obtain ⟨_,h,ij,s⟩ := phase
  exact (Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist s ii ij (p.times_zero_right h.radial))

theorem Cartesian.fixed_remainder (p : Spine Q e f o) (ha : Adjoint Q e f a a)
    (hb : Adjoint Q e f b b) (sub : Plus Q e f a u b) : Adjoint Q e f u u := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,k⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
  obtain ⟨_,s⟩ := ops.sum_exists p.origin ha.1 k.1
  have eq := adjoint_unique p (ha.add p k sub s) hb
  exact ops.cancel p.origin (eq ▸ s) sub ▸ k

theorem Cartesian.middle (p : Spine Q e f o) (ca : ScalarCentre Q e f a)
    (ar : Times Q e f a r u) (ir : Times Q e f i r v) (iu : Times Q e f i u t) :
    Times Q e f a v t := by
  obtain ⟨_,ai⟩ := p.product (product_axes ar).1 (product_axes ir).1
  exact commute_reassociate p ai ir (p.associate (ca ai) ar iu)

theorem Cartesian.last (p : Spine Q e f o) (phase : AxialPhase Q e f o i)
    (cb : ScalarCentre Q e f b) (ib : Times Q e f i b x) (is' : Times Q e f i s y)
    (bs : Times Q e f b s m) (real : Plus Q e f m u l) :
    ∃ w, Times Q e f x y w ∧ Plus Q e f l w u := by
  have ops := Seed.moves p.incidence p.moves
  have ri := (product_axes ib).1
  obtain ⟨_,ii⟩ := p.product ri ri
  obtain ⟨_,im⟩ := p.product ri (product_axis bs)
  obtain ⟨_,w⟩ := p.product (product_axis ii) (product_axis bs)
  have z := p.right_dist (Cartesian.phase_square p phase ii) (p.unit_left (product_axis bs))
    w (p.times_zero_left (product_axis bs))
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr real).2.1
  have zero := ops.plus_zero ru p.origin
  exact ⟨_,p.associate ib (Cartesian.middle p cb bs is' im) (commute_reassociate p ii im w),
    p.plus_medial real (ops.plus_zero (product_axis w) p.origin) z zero
      (ops.commute p.origin zero)⟩

theorem Cartesian.mul_central (p : Spine Q e f o) (phase : AxialPhase Q e f o i)
    (cx : Cartesian Q e f i x a b) (cy : Cartesian Q e f i y r s)
    (ca : ScalarCentre Q e f a) (cb : ScalarCentre Q e f b)
    (xy : Times Q e f x y z) (coef : CartesianProduct Q e f a b r s u v) :
    Cartesian Q e f i z u v := by
  obtain ⟨_,_,_,_,ar,bs,as',br,real,imag⟩ := coef
  have l := cx.realPart.product p cy.realPart ar (ca ar)
  have m := cx.imagPart.product p cy.imagPart bs (cb bs)
  have n := cx.realPart.product p cy.imagPart as' (ca as')
  have k := cx.imagPart.product p cy.realPart br (cb br)
  obtain ⟨_,ib,hx⟩ := cx.value
  obtain ⟨_,is',hy⟩ := cy.value
  have ri := (product_axes ib).1
  obtain ⟨_,iv⟩ := p.product ri imag.1
  obtain ⟨_,il⟩ := p.product ri (product_axis as')
  obtain ⟨_,im⟩ := p.product ri (product_axis br)
  obtain ⟨_,ay⟩ := p.product cx.realPart.1 cy.radial
  obtain ⟨_,iby⟩ := p.product (product_axis ib) cy.radial
  obtain ⟨_,w,sub⟩ := Cartesian.last p phase cb ib is' bs real
  have row := p.left_dist hy ar (Cartesian.middle p ca as' is' il) ay
  have col := p.left_dist hy (p.associate ib br im) w iby
  exact ⟨Cartesian.fixed_remainder p m l real,n.add p k imag imag,_,iv,
    p.plus_medial sub (p.left_dist imag il im iv) row
      ((Seed.moves p.incidence p.moves).commute p.origin col) (p.right_dist hx ay iby xy)⟩

theorem Cartesian.mul (p : Spine Q e f o) (c : Abelian Q e f) (phase : AxialPhase Q e f o i)
    (cx : Cartesian Q e f i x a b) (cy : Cartesian Q e f i y r s)
    (xy : Times Q e f x y z) (coef : CartesianProduct Q e f a b r s u v) :
    Cartesian Q e f i z u v :=
  cx.mul_central p phase cy (fun h => c h) (fun h => c h) xy coef

#print axioms Cartesian.phase_square
#print axioms Cartesian.fixed_remainder
#print axioms Cartesian.middle
#print axioms Cartesian.last
#print axioms Cartesian.mul_central
#print axioms Cartesian.mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
