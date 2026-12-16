import BinaryEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Generation
open NativeIncidencePlane (Origin Radial Times Plus Opposite Conjugate)
open PencilMoves (zero_axis product_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile
namespace Contact
variable {X : Type} {Q : X → X → Prop} {e f o x y z a t v : X}

/- When the mark is incident with itself, the unit column reads +1.
   A product with the opposite factor therefore reads −1. -/
theorem unit_column (p : Spine Q e f o) (ee : Q e e)
    (neg : Plus Q e f z y o) (tz : Times Q e f t z v) :
    Q e v ↔ ∃ c, Times Q e f t y c ∧ Opposite Q e f e c := by
  have ops := Seed.moves p.incidence p.moves
  have rt := (product_axes tz).1
  constructor
  · intro hit
    obtain ⟨_,_,g,_⟩ := neg.2
    obtain ⟨_,ty⟩ := p.product rt g.2.1
    have eq := ContactsTest.print_neighbour p (product_axis tz) (.inl rfl) (p.symmetric hit) ee
    exact ⟨_,ty,o,p.origin,eq ▸ p.left_dist neg tz ty (p.times_zero_right rt)⟩
  rintro ⟨_,ty,_,ho,s⟩
  have sum := p.left_dist neg tz ty (p.times_zero_right rt)
  have eq := ops.cancel p.origin (ops.commute p.origin sum)
    (ops.commute p.origin (p.pin ho ▸ s))
  exact eq.symm ▸ ee

theorem star_iff (p : Spine Q e f o) (ee : Q e e) :
    Projective.star Q e x y ↔ ∃ z, Adjoint Q e f x z ∧ Plus Q e f z y o := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · intro s
    have c := (projective_star_iff p).mp s
    obtain ⟨z,yz⟩ := ops.solve p.origin c.2.1 (zero_axis p.origin)
    obtain ⟨_,_,g,_⟩ := yz.2
    have zy := ops.commute p.origin yz
    refine ⟨z,?_,zy⟩
    suffices a : Adjoint Q e f z x from a.reverse p
    apply (adjoint_iff p g.2.1 c.1).mpr
    intro t v tz
    have symm : Q x t ↔ Q t x := ⟨p.symmetric,p.symmetric⟩
    exact symm.trans ((c.2.2 t (product_axes tz).1).trans (unit_column p ee zy tz).symm)
  rintro ⟨z,ax,zy⟩
  obtain ⟨_,_,g,_⟩ := zy.2
  refine (projective_star_iff p).mpr ⟨ax.radial,g.2.1,?_⟩
  intro t rt
  obtain ⟨_,tz⟩ := p.product rt ax.1
  have symm : Q t x ↔ Q x t := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (((ax.reverse p).at_unit p tz).trans (unit_column p ee zy tz))

/- Keep the order of the factors. The other square starts at the
   adjoint point, so commutativity is unnecessary. -/
theorem negative_square (p : Spine Q e f o) (ee : Q e e) (n : Flow.SquareNorm Q e x a) :
    ∃ b, SquareValue Q e f b ∧ Plus Q e f b a o := by
  obtain ⟨_,star,mul⟩ := n
  obtain ⟨_,ax,neg⟩ := (star_iff p ee).mp star
  have tx := (p.incidence.projective_times p.moves _ _ _).mp mul
  obtain ⟨_,zx⟩ := p.product ax.1 ax.radial
  exact ⟨_,⟨_,_,ax.reverse p,zx⟩,p.right_dist neg zx tx (p.times_zero_left ax.radial)⟩

theorem unit_negative (p : Spine Q e f o) (ee : Q e e) (h : Plus Q e f e x o) :
    Flow.SquareNorm Q e e x ∧ Flow.SquareNorm Q e x x := by
  have ops := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,_,g,_⟩ := h.2
  obtain ⟨_,ax⟩ := adjoint_exists p g.2.1
  obtain ⟨_,ho,s⟩ := (adjoint_unit p).negative p ax ⟨_,p.origin,h⟩
  have cx : Adjoint Q e f x x := ops.cancel p.origin (p.pin ho ▸ s) h ▸ ax
  exact ⟨⟨x,(star_iff p ee).mpr ⟨e,adjoint_unit p,h⟩,(mul _ _ _).mpr (p.unit_right g.2.1)⟩,
    ⟨e,(star_iff p ee).mpr ⟨x,cx,ops.commute p.origin h⟩,(mul _ _ _).mpr (p.unit_left g.2.1)⟩⟩

#print axioms unit_column
#print axioms star_iff
#print axioms negative_square
#print axioms unit_negative

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
