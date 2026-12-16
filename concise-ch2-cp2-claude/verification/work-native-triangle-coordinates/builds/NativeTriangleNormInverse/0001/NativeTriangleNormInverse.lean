import NativeTriangleNormSquare

/-! Scale the adjoint point by the inverse of its nonzero norm.
Centrality of norms suffices to move this factor past the phase. -/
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


def CartesianInverse (Q : X → X → Prop) (e f a b n u v : X) :=
  Times Q e f n u a ∧ ∃ s, Times Q e f n v s ∧ Opposite Q e f b s

theorem CartesianInverse.single (p : Spine Q e f o) (live : ¬ Origin Q n)
    (d : CartesianInverse Q e f a b n u v) (g : CartesianInverse Q e f a b n r s) :
    u=r ∧ v=s := by
  obtain ⟨nu,_,nv,_,hz,bv⟩ := d
  obtain ⟨nr,_,ns,_,hw,bs⟩ := g
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin (p.pin hz ▸ bv) (p.pin hw ▸ bs)
  exact ⟨cancel_factor p.incidence.rays live nu nr,cancel_factor p.incidence.rays live nv ns⟩

theorem Cartesian.neg_component (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (xz : Adjoint Q e f x z) :
    ∃ s, Plus Q e f b s o ∧ Cartesian Q e f i z a s := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ij,_,zero⟩ := q
  obtain ⟨_,ib,ax'⟩ := ax.value
  obtain ⟨s,bs⟩ := ops.solve p.origin ax.imagPart.1 (zero_axis p.origin)
  have rs := ((p.incidence.projective_plus p.moves _ _ _).mpr bs).2.1
  obtain ⟨_,sk⟩ := adjoint_exists p rs
  obtain ⟨_,bk⟩ := ops.sum_exists p.origin ax.imagPart.1 sk.1
  have fixed := adjoint_unique p (ax.imagPart.add p sk bs bk) (adjoint_zero p)
  have hs : Adjoint Q e f s s := ops.cancel p.origin (fixed ▸ bk) bs ▸ sk
  obtain ⟨_,is'⟩ := p.product ij.radial rs
  obtain ⟨_,bj⟩ := p.product ax.imagPart.1 ij.1
  obtain rfl := ops.cancel p.origin
    (p.left_dist bs ib is' (p.times_zero_right ij.radial))
    (p.right_dist zero ib (fixed_centre p m ax.imagPart bj) (p.times_zero_left ax.imagPart.1))
  obtain ⟨_,av⟩ := ops.sum_exists p.origin ax.realPart.1 (product_axis is')
  have eq := adjoint_unique p (ax.realPart.add p (ij.product p ax.imagPart ib bj) ax' av) xz
  exact ⟨_,bs,ax.realPart,hs,_,is',eq ▸ av⟩

theorem Cartesian.inverse_central (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) (nx : ¬ Origin Q x) :
    ∃ y u v, Cartesian Q e f i y u v ∧ CartesianInverse Q e f a b n u v ∧
      Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ z, Inverse Q e f x z ∨ Inverse Q e f z x → z=y := by
  obtain ⟨z,adj,xz⟩ := ax.norm_central p m q k
  have live := p.product_nonzero nx (adj.live p nx) xz
  have fn := adj.product p (adj.reverse p) xz xz
  obtain ⟨d,rd,_,nd,dn,un⟩ := p.two_sided_inverse fn.radial live
  obtain ⟨_,ad⟩ := adjoint_exists p rd
  have fd : Adjoint Q e f d d := un _ (.inr (fn.inverse p ad nd)) ▸ ad
  have cd := fixed_centre p m fd
  obtain ⟨s,bs,g⟩ := ax.neg_component p m q adj
  obtain ⟨_,is',az⟩ := g.value
  obtain ⟨u,da⟩ := p.product rd ax.realPart.1
  obtain ⟨v,ds⟩ := p.product rd g.imagPart.1
  obtain ⟨y,dz⟩ := p.product rd adj.1
  obtain ⟨_,di⟩ := p.product rd (product_axes is').1
  obtain ⟨_,iv⟩ := p.product (product_axes is').1 (product_axis ds)
  have dis := mul_chain p di is' (p.associate (cd di) ds iv)
  have cy : Cartesian Q e f i y u v :=
    ⟨fd.product p ax.realPart da (cd da),fd.product p g.imagPart ds (cd ds),
      _,iv,p.left_dist az da dis dz⟩
  obtain ⟨_,dx⟩ := p.product rd ax.radial
  have xy := mul_chain p (cd dx) dz (p.associate dx xz dn)
  refine ⟨_,_,_,cy,⟨p.inverse_undo nd da,_,p.inverse_undo nd ds,_,p.origin,bs⟩,xy,?_,?_⟩
  · obtain ⟨_,_,_,_,kx,r⟩ := p.two_sided_inverse ax.radial nx
    exact (r _ (.inl xy)).symm ▸ kx
  intro l hl
  obtain ⟨_,_,_,_,_,r⟩ := p.two_sided_inverse ax.radial nx
  exact (r _ hl).trans (r _ (.inl xy)).symm

#print axioms CartesianInverse
#print axioms CartesianInverse.single
#print axioms Cartesian.neg_component
#print axioms Cartesian.inverse_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
