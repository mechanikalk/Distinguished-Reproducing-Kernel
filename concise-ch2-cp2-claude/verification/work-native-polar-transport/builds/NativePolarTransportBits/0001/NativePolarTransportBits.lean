import NativePolarTransportOperationsPower

/-! The idempotent axial factors are exactly the two marks for false and true. Comparing the product and the remainder of the sum gives both truth tables. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

open AreaLaw
variable (p : Spine Q e f o)
include p

theorem area_bit_iff : AreaBit Q e f x ↔ x=o ∨ x=e := by
  apply (area_product_iff p x x x).trans
  constructor
  · intro xx
    have rx := (product_axes xx).1
    rcases p.split rx with hx|nx
    · exact .inl (p.pin hx)
    · exact .inr (p.cancel_right nx xx (p.unit_left rx))
  · rintro (h|h)
    · rw [h]
      exact p.times_zero_left (zero_axis p.origin)
    · rw [h]
      exact p.unit_left (.inl rfl)

theorem area_both_iff (hx : AreaBit Q e f x) (hy : AreaBit Q e f y) :
    AreaBoth Q e f x y z ↔ ((x=o ∨ y=o) ∧ z=o) ∨ (x=e ∧ y=e ∧ z=e) := by
  have rx := (product_axes ((area_product_iff p _ _ _).mp hx)).1
  have ry := (product_axes ((area_product_iff p _ _ _).mp hy)).1
  constructor
  · rintro ⟨_,_,g⟩
    have m := (area_product_iff p _ _ _).mp g
    rcases (area_bit_iff p).mp hx with xo|xe
    · rw [xo] at m
      exact .inl ⟨.inl xo,p.incidence.rays.single m (p.times_zero_left ry)⟩
    rcases (area_bit_iff p).mp hy with yo|ye
    · rw [yo] at m
      exact .inl ⟨.inr yo,p.incidence.rays.single m (p.times_zero_right rx)⟩
    rw [xe] at m
    exact .inr ⟨xe,ye,(p.incidence.rays.single m (p.unit_left ry)).trans ye⟩
  · intro h
    refine ⟨hx,hy,(area_product_iff p _ _ _).mpr ?_⟩
    rcases h with ⟨xo|yo,zo⟩|⟨xe,ye,ze⟩
    · rw [xo,zo]
      exact p.times_zero_left ry
    · rw [yo,zo]
      exact p.times_zero_right rx
    · rw [xe,ye,ze]
      exact p.unit_left (.inl rfl)

theorem area_either_iff (a : Anchor Q e) (hx : AreaBit Q e f x) (hy : AreaBit Q e f y) :
    AreaEither Q e f x y z ↔ (x=o ∧ y=o ∧ z=o) ∨ ((x=e ∨ y=e) ∧ z=e) := by
  have rx := (product_axes ((area_product_iff p _ _ _).mp hx)).1
  have ry := (product_axes ((area_product_iff p _ _ _).mp hy)).1
  have m := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,_,t,b,sum,mul,sub⟩
    have s := (area_sum_iff p a _ _ _).mp sum
    have u := (area_product_iff p _ _ _).mp mul
    have v := (area_difference_iff p _ _ _).mp sub
    rcases (area_bit_iff p).mp hx with xo|xe
    · rw [xo] at s u
      rw [p.incidence.rays.single u (p.times_zero_left ry)] at v
      have zy := m.cancel p.origin v s
      rcases (area_bit_iff p).mp hy with yo|ye
      · exact .inl ⟨xo,yo,zy.trans yo⟩
      · exact .inr ⟨.inr ye,zy.trans ye⟩
    · rw [xe] at s u
      rw [p.incidence.rays.single u (p.unit_left ry)] at v
      exact .inr ⟨.inl xe,m.cancel p.origin v (m.commute p.origin s)⟩
  · intro h
    obtain ⟨t,s⟩ := m.sum_exists p.origin rx ry
    obtain ⟨b,u⟩ := p.product rx ry
    refine ⟨hx,hy,t,b,(area_sum_iff p a _ _ _).mpr s,(area_product_iff p _ _ _).mpr u,
      (area_difference_iff p _ _ _).mpr ?_⟩
    change Plus Q e f b z t
    rcases h with ⟨xo,yo,zo⟩|⟨xe|ye,ze⟩
    · rw [xo] at u
      rw [xo,yo] at s
      rw [p.incidence.rays.single u (p.times_zero_left ry),zo]
      exact s
    · rw [xe] at s u
      rw [p.incidence.rays.single u (p.unit_left ry),ze]
      exact m.commute p.origin s
    · rw [ye] at s u
      rw [p.incidence.rays.single u (p.unit_right rx),ze]
      exact s

theorem direct_area_operations (a : Anchor Q e) (rx : Radial Q e x) (ry : Radial Q e y) :
    AxisValue Q e (AreaSum Q e f x y) ∧ AxisValue Q e (AreaDifference Q e f x y) ∧
    AxisValue Q e (AreaProduct Q e f x y) := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := m.sum_exists p.origin rx ry
  obtain ⟨_,d⟩ := m.solve p.origin ry rx
  obtain ⟨_,t⟩ := p.product rx ry
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr d).2.1
  exact ⟨⟨_,s.1,(area_sum_iff p a _ _ _).mpr s,
      fun _ u => m.single p.origin ((area_sum_iff p a _ _ _).mp u) s⟩,
    ⟨_,rd,(area_difference_iff p _ _ _).mpr d,
      fun _ u => m.cancel p.origin ((area_difference_iff p _ _ _).mp u) d⟩,
    ⟨_,product_axis t,(area_product_iff p _ _ _).mpr t,
      fun _ u => p.incidence.rays.single ((area_product_iff p _ _ _).mp u) t⟩⟩

#print axioms area_bit_iff
#print axioms area_both_iff
#print axioms area_either_iff
#print axioms direct_area_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
