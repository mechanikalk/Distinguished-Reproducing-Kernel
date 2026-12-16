import NativeReplaySolution

/-! Either member of a slide can be the endpoint on a marked radial.
An arbitrary pair reduces to the first radial through these moves alone. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Radial Same)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {k : X → X → X}

def AxialSlides (Q : X → X → Prop) (e f : X) (k : X → X → X) :=
  ∀ d x y, (Radial Q e y ∨ Radial Q f y) → (Origin Q d ∨ Same Q d x y) →
    k x d=k y d ∧ k d x=k d y

namespace AxialSlides
variable (C : ChartMap Q) (h : AxialSlides Q C.E C.F k)
include h

private theorem move (a b c d u v : Scalar) (ax : c=0 ∨ d=0)
    (eq : a*star u+b*star v=c*star u+d*star v) :
    k (C.xy a b) (C.xy u v)=k (C.xy c d) (C.xy u v) ∧
    k (C.xy u v) (C.xy a b)=k (C.xy u v) (C.xy c d) := by
  apply h _ _ _ _ ((slide_iff C _ _ _ _ _ _).mpr eq)
  rw [ChartMap.E,ChartMap.F,C.radial,C.radial]
  rcases ax with rfl|rfl
  · right; grind only
  · left; grind only

private theorem horizontal (a b c d u v : Scalar) (ax : c=0 ∨ d=0)
    (eq : a*star u+b*star v=c*star u+d*star v) :
    k (C.xy a b) (C.xy u v)=k (C.xy c d) (C.xy u v) :=
  (h.move C _ _ _ _ _ _ ax eq).1

private theorem vertical (a b c d u v : Scalar) (ax : c=0 ∨ d=0)
    (eq : u*star a+v*star b=u*star c+v*star d) :
    k (C.xy u v) (C.xy a b)=k (C.xy u v) (C.xy c d) := by
  have hs := congrArg star eq
  rw [star_add,star_mul,star_mul,star_add,star_mul,star_mul,star_involutive,
    star_involutive,star_involutive,star_involutive] at hs
  exact (h.move C _ _ _ _ _ _ ax (by grind only)).2

/-- Move a vertical first argument to the horizontal axis by using
a second argument whose first coordinate is the unit. -/
private theorem bridge (b d : Scalar) :
    k (C.xy 0 b) (C.xy 0 d)=k (C.axisPoint (b*star d)) C.E := by
  let t := b*star d
  calc
    _ = k (C.xy 0 b) (C.xy 1 d) :=
      (h.vertical C 1 d 0 d _ _ (.inl rfl) (by grind only)).symm
    _ = k (C.xy t 0) (C.xy 1 d) :=
      h.horizontal C _ _ _ _ _ _ (.inr rfl) (by rw [star_one]; unfold t; grind only)
    _ = k (C.xy t 0) (C.xy 1 0) :=
      h.vertical C _ _ _ _ _ _ (.inr rfl) (by grind only)

theorem reduce (a b c d : Scalar) :
    k (C.xy a b) (C.xy c d)=k (C.axisPoint (a*star c+b*star d)) C.E := by
  by_cases hc : star c=0
  · have hc' : c=0 := (star_involutive c).symm.trans ((congrArg star hc).trans star_zero)
    subst c
    rw [star_zero,show a*0+b*star d=b*star d by grind only]
    exact (h.horizontal C a b 0 b 0 d (.inl rfl) (by rw [star_zero]; grind only)).trans
      (h.bridge C b d)
  let t := a*star c+b*star d
  let r := t*(star c)⁻¹
  have hr : r*star c=t := by
    have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hc
    unfold r
    grind only
  calc
    _ = k (C.xy r 0) (C.xy c d) :=
      h.horizontal C _ _ _ _ _ _ (.inr rfl) (by unfold t at hr; grind only)
    _ = k (C.xy r 0) (C.xy c 0) :=
      h.vertical C _ _ _ _ _ _ (.inr rfl) (by grind only)
    _ = k (C.xy r 0) (C.xy c 1) :=
      (h.vertical C c 1 c 0 _ _ (.inr rfl) (by grind only)).symm
    _ = k (C.xy 0 t) (C.xy c 1) :=
      h.horizontal C _ _ _ _ _ _ (.inl rfl) (by rw [star_one]; grind only)
    _ = k (C.xy 0 t) (C.xy 0 1) :=
      h.vertical C _ _ _ _ _ _ (.inl rfl) (by grind only)
    _ = k (C.axisPoint t) C.E := by
      rw [h.bridge C,star_one,show t*1=t by grind only]

theorem full : Slides Q k :=
  slides_of_pairing C (fun t => k (C.axisPoint t) C.E) (h.reduce C)

end AxialSlides

theorem axial_slides_iff (C : ChartMap Q) : AxialSlides Q C.E C.F k ↔ Slides Q k :=
  ⟨fun h => h.full C,fun h d x y _ => h d x y⟩

#print axioms AxialSlides
#print axioms AxialSlides.reduce
#print axioms axial_slides_iff
end Concise.NativeIncidenceDiagram
