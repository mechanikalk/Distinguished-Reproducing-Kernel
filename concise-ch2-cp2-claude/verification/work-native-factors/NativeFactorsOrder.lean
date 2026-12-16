import NativeFactorsRecover

/-! A common factor value after transposing the two slots identifies the adjoint. Transport through the comparison maps reverses product order while the translated factors preserve it. -/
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

theorem factor_adjoint (p : Spine Q e f o) (h : SharesRow (Projective.form Q e true) Q D e g)
    (rx : Radial Q e x) (dx : D x u) (k : Projective.pairing Q e u g b) :
    Adjoint Q e f x b := by
  obtain ⟨_,l,j⟩ := h _ _ rx dx
  obtain ⟨_,t,s⟩ := l
  obtain ⟨_,v,r⟩ := j
  have a := p.incidence.projective_plus p.moves
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin ((a _ _ _).mp s) ((a _ _ _).mp r)
  exact pair_unique p v k ▸ pair_hermitian p (p.unit_pair rx) t

variable (p : Spine Q e f o) (anc : Anchor Q e) (d : Bridge Q Q D) (de : D e g)
  (h : SharesRow (Projective.form Q e true) Q D e g)
include p anc d de h

theorem factor_image (m : Generation.Parallel Q M) (mo : M o o) (mx : M e x)
    (t : Transported D M e a) : Adjoint Q e f x a := by
  obtain ⟨u,dx⟩ := d.left x
  have s := transport_parallel d m
  have k : Transported D M o o := ⟨_,_,p.bridge_pin d,mo,p.bridge_pin d⟩
  have ra := p.parallel_axis s k (.inl rfl) t
  exact factor_adjoint p h (p.parallel_axis m mo (.inl rfl) mx) dx
    (pair_left p s k t ⟨_,_,de,mx,dx⟩ (image_norm p anc d de) (p.unit_right ra))

theorem factor_order : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact p.incidence.rays.single (p.times_zero_left ry) xy ▸ p.times_zero_right ry
  obtain ⟨N,m,mo,mx⟩ := p.normalize rx nx
  have s := transport_parallel d m
  have k : Transported D N o o := ⟨_,_,p.bridge_pin d,mo,p.bridge_pin d⟩
  obtain ⟨a,t⟩ := s.total e
  have j := factor_image p anc d de h m mo mx t
  obtain ⟨u,dy⟩ := d.left y
  obtain ⟨v,dz⟩ := d.left z
  obtain ⟨_,_,r,_⟩ := pair_value p u g
  have l := factor_adjoint p h ry dy r
  obtain ⟨_,ar⟩ := p.product j.1 r.1
  have gy := pair_left p s k t ⟨_,_,dy,p.parallel_at m mo mx xy,dz⟩ r ar
  have w := factor_adjoint p h (product_axis xy) dz gy
  obtain ⟨_,yx⟩ := p.product ry rx
  exact adjoint_unique p ((j.reverse p).product p (l.reverse p) ar yx) (w.reverse p) ▸ yx

theorem factor_start : Start Q e f o := by
  have c : Abelian Q e f := factor_order p anc d de h
  obtain ⟨_,_,ho,_,t,w⟩ := anc
  exact ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr c,
    (contact_iff p).mpr ⟨_,_,ho,t,w⟩⟩

#print axioms factor_adjoint
#print axioms factor_image
#print axioms factor_order
#print axioms factor_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
