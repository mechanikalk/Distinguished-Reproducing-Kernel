import NativeTableResponseFlip

/-! No marked scalar doubled on the right can equal the unit. Apply this
to the square of the compact table entry at the ordered pair of units. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w t : X}
variable (p : Spine Q e f o)
include p

theorem marked_double_ne_unit (fresh : NoReturn Q e) (two : Plus Q e f e e t)
    (mx : Mark Q e x) : ¬ Times Q e f x t e := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have one : Radial Q e e := .inl rfl
  have me := (Mark.zero p.origin).step ((add _ _ _).mpr
    (m.commute p.origin (m.plus_zero one p.origin)))
  have mt := mark_add p me me two
  refine mx.induction (fun w => ¬ Times Q e f w t e) ?_ ?_
  · intro z hz bad
    obtain rfl := p.pin hz
    exact p.unit ((p.incidence.rays.single (p.times_zero_left mt.radial) bad) ▸ p.origin)
  · intro y z my _ inc bad
    obtain ⟨j,jt⟩ := p.product my.radial mt.radial
    obtain ⟨w,jw⟩ := m.sum_exists p.origin (mark_mul p my mt jt).radial one
    obtain ⟨_,we⟩ := m.sum_exists p.origin jw.1 one
    have jte := p.right_dist ((add _ _ _).mp inc) jt (p.unit_left mt.radial) bad
    obtain rfl := p.plus_assoc jw two we jte
    have eq := m.cancel p.origin (m.commute p.origin we) (m.plus_zero one p.origin)
    exact fresh (mark_mul p my mt jt) ((add _ _ _).mpr jw) (eq.symm ▸ p.origin)

theorem flipped_witness (a : Anchor Q e) (k : Agree K (Dual Q e true)) :
    ∃ z, K e e z ∧ ¬ Flipped Q e K e e z := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have one : Radial Q e e := .inl rfl
  have me := (Mark.zero p.origin).step ((add _ _ _).mpr
    (m.commute p.origin (m.plus_zero one p.origin)))
  obtain ⟨u,two⟩ := m.sum_exists p.origin one one
  have mu := mark_add p me me two
  have fresh : NoReturn Q e := no_return p a
  have nu := fresh me ((add _ _ _).mpr two)
  obtain ⟨v,sq⟩ := p.product mu.radial mu.radial
  have mv := mark_mul p mu mu sq
  obtain ⟨z,cu⟩ := p.product mv.radial mu.radial
  have mz := mark_mul p mv mu cu
  have nz := p.product_nonzero (p.product_nonzero nu nu sq) nu cu
  have form := p.unit_form two
  refine ⟨z,(k _ _ _).mpr ⟨u,form,v,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩,?_⟩
  rintro ⟨w,kw,neg|inv⟩
  · exact nz neg.2
  obtain ⟨d,hd,cube⟩ := (k _ _ _).mp kw
  obtain ⟨_,_,_,unique⟩ := form_value p true e e
  obtain rfl := (unique d hd).trans (unique u form).symm
  obtain ⟨_,sq',cu'⟩ := (show Cube Q e _ w from cube)
  obtain rfl := p.incidence.rays.single sq ((mul _ _ _).mp sq')
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp cu') cu
  obtain ⟨_,zv⟩ := p.product mz.radial mv.radial
  exact marked_double_ne_unit p fresh two (mark_mul p mz mv zv)
    (p.associate zv cu ((mul _ _ _).mp inv))

theorem flipped_distinct (a : Anchor Q e) (_c : Abelian Q e f) (k : Agree K (Dual Q e true)) :
    ¬ Agree K (Flipped Q e K) := by
  obtain ⟨_,g,n⟩ := flipped_witness p a k
  exact fun eq => n ((eq _ _ _).mp g)

#print axioms marked_double_ne_unit
#print axioms flipped_witness
#print axioms flipped_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
