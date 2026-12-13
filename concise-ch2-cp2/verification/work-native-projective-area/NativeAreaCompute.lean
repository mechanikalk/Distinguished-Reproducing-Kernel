import NativeAreaComputeArithmetic

/-! Unit area detects the inverse and idempotent area detects the two truth values. The gates are built using only area operations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l h q n : X}
variable (p : ReciprocalPanel Q e f i)
include p

open NativeIncidencePlane (Inverse Bit Both EitherBit)

def AreaInverse (Q : X → X → Prop) (e f x y : X) := AreaProduct Q e f x y e

def AreaBit (Q : X → X → Prop) (e f x : X) := AreaProduct Q e f x x x

def AreaBoth (Q : X → X → Prop) (e f x y z : X) :=
  AreaBit Q e f x ∧ AreaBit Q e f y ∧ AreaProduct Q e f x y z

def AreaEither (Q : X → X → Prop) (e f x y z : X) :=
  AreaBit Q e f x ∧ AreaBit Q e f y ∧
    ∃ a b, AreaSum Q e f x y a ∧ AreaProduct Q e f x y b ∧ AreaDifference Q e f a b z

theorem area_operations (rx : Radial Q e x) (ry : Radial Q e y) :
    AxisValue Q e (AreaSum Q e f x y) ∧ AxisValue Q e (AreaDifference Q e f x y) ∧
    AxisValue Q e (AreaProduct Q e f x y) := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,add⟩ := m.sum_exists ho rx ry
  obtain ⟨_,sub⟩ := m.solve ho ry rx
  obtain ⟨_,mul⟩ := m.product_exists g pr rx ry
  exact ⟨⟨_,add.1,(area_sum_iff p _ _ _).mpr add,fun _ h => m.single ho ((area_sum_iff p _ _ _).mp h) add⟩,
    ⟨_,((m.vertical ho).mpr sub).axes.2.1,(area_difference_iff p _ _ _).mpr sub,
      fun _ h => m.cancel ho ((area_difference_iff p _ _ _).mp h) sub⟩,
    ⟨_,product_axis mul,(area_product_iff p _ _ _).mpr mul,
      fun _ h => (m.full_rays g pr).single ((area_product_iff p _ _ _).mp h) mul⟩⟩

theorem area_inverse_iff (x y : X) : AreaInverse Q e f x y ↔ Inverse Q e f x y :=
  area_product_iff p x y e

theorem area_inverse_laws (rx : Radial Q e x) :
    ¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧
      AreaInverse Q e f x y ∧ AreaInverse Q e f y x ∧
      (∀ z, AreaInverse Q e f x z ∨ AreaInverse Q e f z x → z=y) ∧
      ∀ a b c, AreaProduct Q e f y a b → AreaProduct Q e f x b c → a=c := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  constructor
  · intro nx
    obtain ⟨y,ry,ny,t,u,one⟩ := m.two_sided_inverse g pr hb rx nx
    exact ⟨y,ry,ny,(area_inverse_iff p _ _).mpr t,(area_inverse_iff p _ _).mpr u,
      fun z h => one z ((or_congr (area_inverse_iff p x z) (area_inverse_iff p z x)).mp h),
      fun _ _ _ a b => m.undo g pr hb t ((area_product_iff p _ _ _).mp a) ((area_product_iff p _ _ _).mp b)⟩
  · rintro ⟨_,_,_,t,_⟩
    exact (m.factors_nonzero g pr ((area_inverse_iff p _ _).mp t) (m.unit_from_reflection g)).1

theorem area_bit_iff (x : X) : AreaBit Q e f x ↔ Bit Q e x := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  apply (area_product_iff p x x x).trans
  constructor
  · intro xx
    have rx := product_axis xx
    rcases m.origin_split g rx with zero|nz
    · exact .inl zero
    · exact .inr (PencilMoves.cancel_factor (m.full_rays g pr) nz xx (m.times_one g rx))
  · rintro (zero|rfl)
    · exact p.mul_zero (zero_axis zero) zero
    · exact m.times_one g (.inl rfl)

theorem area_both_iff (x y z : X) : AreaBoth Q e f x y z ↔ Both Q e f x y z :=
  and_congr (area_bit_iff p x) (and_congr (area_bit_iff p y) (area_product_iff p x y z))

theorem area_either_iff (x y z : X) : AreaEither Q e f x y z ↔ EitherBit Q e f x y z :=
  and_congr (area_bit_iff p x) (and_congr (area_bit_iff p y)
    (exists_congr fun a => exists_congr fun b => and_congr (area_sum_iff p x y a)
      (and_congr (area_product_iff p x y b) (area_difference_iff p a b z))))

theorem area_gates (hx : AreaBit Q e f x) (hy : AreaBit Q e f y)
    (add : Plus Q e f x y s) (mul : Times Q e f x y a) (sub : Difference Q e f s a b) (z : X) :
    (AreaBoth Q e f x y z ↔ z=a) ∧ (AreaEither Q e f x y z ↔ z=b) := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  have ray := m.full_rays g pr
  refine ⟨⟨fun h => ray.single ((area_product_iff p _ _ _).mp h.2.2) mul,
    fun eq => ⟨hx,hy,(area_product_iff p _ _ _).mpr (eq.symm ▸ mul)⟩⟩,
    ?_,fun eq => ⟨hx,hy,s,a,(area_sum_iff p _ _ _).mpr add,(area_product_iff p _ _ _).mpr mul,
      (area_difference_iff p _ _ _).mpr (eq.symm ▸ sub)⟩⟩
  rintro ⟨_,_,_,_,u,v,w⟩
  obtain rfl := m.single ho ((area_sum_iff p _ _ _).mp u) add
  obtain rfl := ray.single ((area_product_iff p _ _ _).mp v) mul
  exact m.cancel ho ((area_difference_iff p _ _ _).mp w) sub

theorem area_truth (ho : Origin Q o) (z : X) :
    (AreaBoth Q e f o o z ↔ z=o) ∧ (AreaBoth Q e f o e z ↔ z=o) ∧
    (AreaBoth Q e f e o z ↔ z=o) ∧ (AreaBoth Q e f e e z ↔ z=e) ∧
    (AreaEither Q e f o o z ↔ z=o) ∧ (AreaEither Q e f o e z ↔ z=e) ∧
    (AreaEither Q e f e o z ↔ z=e) ∧ (AreaEither Q e f e e z ↔ z=e) ∧
    (AreaDifference Q e f e o z ↔ z=e) ∧ (AreaDifference Q e f e e z ↔ z=o) := by
  obtain ⟨_,m,g,_⟩ := p.toPanel
  have low := (area_bit_iff p o).mpr (.inl ho)
  have high := (area_bit_iff p e).mpr (.inr rfl)
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis ho
  have oo := m.plus_zero ro ho
  have eo := m.plus_zero re ho
  have oe := m.commute ho eo
  obtain ⟨_,ee⟩ := m.sum_exists ho re re
  have a := area_gates p low low oo (p.mul_zero ro ho) oo z
  have b := area_gates p low high oe (m.times_one g ro) oe z
  have c := area_gates p high low eo (p.mul_zero re ho) oe z
  have d := area_gates p high high ee (m.times_one g re) ee z
  exact ⟨a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2,
    (area_difference_iff p _ _ _).trans ⟨fun h => m.cancel ho h oe,fun eq => eq.symm ▸ oe⟩,
    (area_difference_iff p _ _ _).trans ⟨fun h => m.cancel ho h eo,fun eq => eq.symm ▸ eo⟩⟩

#print axioms AreaInverse
#print axioms AreaBit
#print axioms AreaBoth
#print axioms AreaEither
#print axioms area_operations
#print axioms area_inverse_iff
#print axioms area_inverse_laws
#print axioms area_bit_iff
#print axioms area_both_iff
#print axioms area_either_iff
#print axioms area_gates
#print axioms area_truth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
