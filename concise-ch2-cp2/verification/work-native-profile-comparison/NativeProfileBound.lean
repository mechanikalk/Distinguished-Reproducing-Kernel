import NativeLookupSolution

/-! On a finite drawing, dividing by one plus a nonnegative
ratio gives a genuine two-sided reciprocal. The complementary
ratio witnesses the upper bound, even when the increment is zero. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Inverse Conjugate)
open PencilMoves (product_axis drawn_axis)
variable {X : Type} {Q : X → X → Prop} {e f i u v z y j : X}

def Certificate (Q : X → X → Prop) (e f i z y : X) :=
  Inverse Q e f z y ∧ Inverse Q e f y z ∧
  (∀ w, Inverse Q e f z w ∨ Inverse Q e f w z → w=y) ∧
  PositiveRatio Q e f y ∧ FiniteReal Q e f y ∧
  Conjugate Q e f y y ∧ Drawn Q e f i y ∧
  ∃ c, NonnegRatio Q e f c ∧ Plus Q e f y c e

theorem ratio_real (g : PositiveRatio Q e f y) : FiniteReal Q e f y := by
  obtain ⟨_,_,d,a,t⟩ := g
  exact ⟨_,_,d,a.literal,t⟩

theorem reciprocal (h : Three Q e f i) (nj : NonnegRatio Q e f j)
    (add : Plus Q e f e j z) : PositiveRatio Q e f z ∧ ∃ y, Certificate Q e f i z y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have pos := h.positive_sum h.ratio_unit nj add
  obtain ⟨y,ry,ny,left,right,unique,undo⟩ :=
    (h.inverse z add.1).mp (h.ratio_nonzero pos)
  have py := (h.strict_iff (h.nonneg_divide pos (.inr h.ratio_unit) left)).mpr ny
  have real := ratio_real py
  refine ⟨pos,y,left,right,unique,py,real,h.real_conj real,h.real_drawn real,?_⟩
  have rj := ((p.vertical ho).mpr add).axes.2.1
  obtain ⟨_,yc⟩ := p.product_exists r s ry rj
  obtain ⟨_,zc⟩ := p.product_exists r s add.1 (product_axis yc)
  have total := p.left_dist r s h.no_box add (p.times_one r ry) yc right
  exact ⟨_,h.nonneg_divide pos nj ((undo _ _ _ yc zc).symm ▸ zc),total⟩

theorem certificate_unique (a : Certificate Q e f i z u)
    (b : Certificate Q e f i z v) : u=v :=
  b.2.2.1 u (.inl a.1)

theorem rapid_drawn {a : Nat → X} (ha : PointRapid Q e f i a) (n : Nat) :
    Drawn Q e f i (a n) := by
  obtain ⟨_,enc,_⟩ := ha
  obtain ⟨t,_,g⟩ := enc n
  exact ⟨t,g⟩

#print axioms Certificate
#print axioms ratio_real
#print axioms reciprocal
#print axioms certificate_unique
#print axioms rapid_drawn
end Concise.NativeIncidenceDiagram.LocalBook.Profile
