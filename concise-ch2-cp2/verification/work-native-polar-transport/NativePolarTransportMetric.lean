import NativePolarTransportPair
import NativePolarTransportClean

/-! Ordered normalization. The numerator is multiplied on the right by
the inverse of the ordered diagonal product. This constructs both
readings without assuming a symmetry between the arguments. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation
open NativeIncidencePlane (Origin Radial Times Conjugate Pairing)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z d : X} {s : Bool}
variable (p : Spine Q e f o)
include p

theorem projective_pair_iff (a : Anchor Q e) :
    Projective.pairing Q e x y z ↔ Pairing Q e f x y z := by
  constructor
  · intro h
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,_,j⟩ := p.cover y
    obtain ⟨_,cx⟩ := adjoint_exists p j.1
    obtain ⟨_,cy⟩ := adjoint_exists p j.2.1
    obtain ⟨_,m⟩ := p.product g.1 cx.1
    obtain ⟨_,n⟩ := p.product g.2.1 cy.1
    obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
      (product_axis m) (product_axis n)
    have eq := pair_unique p (pair_grid p g j cx cy m n sum) h
    exact ⟨_,_,_,_,_,_,_,_,g,j,adjoint_conjugate p a cx,adjoint_conjugate p a cy,m,n,eq ▸ sum⟩
  · rintro ⟨_,_,_,_,_,_,_,_,g,j,cx,cy,m,n,sum⟩
    exact pair_grid p g j ((conjugate_iff p a).mp cx) ((conjugate_iff p a).mp cy) m n sum

theorem projective_star_iff : Projective.star Q e x y ↔ Conjugate Q e f x y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w => imp_congr Iff.rfl ?_))
  have test : (∃ c, Projective.times Q e w y c ∧ Projective.opposite Q e e c) ↔
      (∃ c, Times Q e f w y c ∧ NativeIncidencePlane.Opposite Q e f e c) :=
    exists_congr fun _ => and_congr (p.incidence.projective_times p.moves _ _ _)
      (exists_congr fun _ => and_congr Iff.rfl (p.incidence.projective_plus p.moves _ _ _))
  exact ⟨fun t => t.trans test,fun t => t.trans test.symm⟩

theorem form_value (s : Bool) (x y : X) : AxisValue Q e (Projective.form Q e s x y) := by
  obtain ⟨b,rb,g,unique⟩ := pair_value p x y
  have q := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  cases s
  · obtain ⟨z,h⟩ := q.solve p.origin rb (.inl rfl)
    have m := (add _ _ _).mpr h
    refine ⟨z,m.2.1,⟨_,g,m⟩,?_⟩
    rintro _ ⟨_,j,k⟩
    obtain rfl := unique _ j
    exact q.cancel p.origin ((add _ _ _).mp k) h
  · obtain ⟨z,h⟩ := q.sum_exists p.origin (.inl rfl) rb
    refine ⟨z,h.1,⟨_,g,(add _ _ _).mpr h⟩,?_⟩
    rintro _ ⟨_,j,k⟩
    obtain rfl := unique _ j
    exact q.single p.origin ((add _ _ _).mp k) h

theorem denom_value (s : Bool) (x y : X) : AxisValue Q e (Projective.denom Q e s x y) := by
  obtain ⟨_,rx,hx,sx⟩ := form_value p s x x
  obtain ⟨_,ry,hy,sy⟩ := form_value p s y y
  obtain ⟨_,m⟩ := p.product rx ry
  have mul := p.incidence.projective_times p.moves
  refine ⟨_,product_axis m,⟨_,hx,_,hy,(mul _ _ _).mpr m⟩,?_⟩
  rintro _ ⟨_,g,_,h,t⟩
  obtain rfl := sx _ g
  obtain rfl := sy _ h
  exact p.incidence.rays.single ((mul _ _ _).mp t) m

theorem compact_live (a : Anchor Q e) (h : Projective.form Q e true x x z) :
    ¬ Origin Q z := by
  obtain ⟨_,u,add⟩ := h
  intro hz
  have hit := (anchor_edge p.incidence p.moves a u.1).mpr
    ⟨_,hz,(p.incidence.projective_plus p.moves _ _ _).mp add⟩
  exact clean p a x ((pair_hit p u).mpr hit)

theorem compact_domain (a : Anchor Q e) (x y : X) :
    Projective.domain Q e true x y := by
  obtain ⟨d,_,g,_⟩ := denom_value p true x y
  refine ⟨d,g,?_⟩
  obtain ⟨_,h,_,k,m⟩ := g
  exact p.product_nonzero (compact_live p a h) (compact_live p a k)
    ((p.incidence.projective_times p.moves _ _ _).mp m)

theorem metric_on_domain (a : Anchor Q e) (g : Projective.domain Q e s x y) :
    ∃ q t, Projective.metric Q e s x y q t ∧
      ∀ u v, Projective.metric Q e s x y u v → u=q ∧ v=t := by
  obtain ⟨_,rd,dn,ud⟩ := denom_value p s x y
  obtain ⟨_,j,nz⟩ := g
  obtain rfl := ud _ j
  obtain ⟨_,rr,_,inv,_,ui⟩ := p.two_sided_inverse rd nz
  obtain ⟨_,rf,b,ub⟩ := form_value p s x y
  obtain ⟨_,c⟩ := conjugate_total p a rf
  obtain ⟨_,w⟩ := p.product rf c.2.1
  obtain ⟨_,t⟩ := p.product (product_axis w) rr
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,q⟩ := ops.solve p.origin (product_axis t) (.inl rfl)
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  refine ⟨_,_,⟨_,dn,_,(mul _ _ _).mpr inv,_,b,_,(projective_star_iff p).mpr c,
    _,(mul _ _ _).mpr w,(mul _ _ _).mpr t,(add _ _ _).mpr q⟩,?_⟩
  rintro _ _ ⟨_,d',_,i',_,b',_,c',_,w',t',q'⟩
  obtain rfl := ud _ d'
  obtain rfl := ui _ (.inl ((mul _ _ _).mp i'))
  obtain rfl := ub _ b'
  obtain rfl := conjugate_unique p a ((projective_star_iff p).mp c') c
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp w') w
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp t') t
  exact ⟨ops.cancel p.origin ((add _ _ _).mp q') q,rfl⟩

theorem metric_value (a : Anchor Q e) (x y : X) :
    ∃ q t, Projective.metric Q e true x y q t ∧
      ∀ u v, Projective.metric Q e true x y u v → u=q ∧ v=t :=
  metric_on_domain p a (compact_domain p a x y)

#print axioms projective_pair_iff
#print axioms projective_star_iff
#print axioms form_value
#print axioms denom_value
#print axioms compact_live
#print axioms compact_domain
#print axioms metric_on_domain
#print axioms metric_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
