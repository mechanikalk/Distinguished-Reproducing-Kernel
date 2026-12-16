import GrowthField

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- A bijection respecting both ring operations and the involution.
    Inversion at zero is intentionally unconstrained in Fld. -/
def Coordinates {E F : Type} [Fld E] [Fld F] (f : Cplx E → F) : Prop :=
  (∀ u v, f u=f v → u=v) ∧ (∀ x, ∃ u, f u=x) ∧
  f (Cplx.ofReal 𝟘) = 𝟘 ∧ f (Cplx.ofReal 𝟙) = 𝟙 ∧
  (∀ u v, f (Cplx.plus u v) = f u + f v) ∧
  (∀ u v, f (Cplx.times u v) = f u * f v) ∧
  (∀ u, f (Cplx.opposite u) = -f u) ∧
  (∀ u, f (Cplx.bar u) = (f u)†)

def ComplexOverFixed (F : Type) [Fld F] :=
  ∃ (E : Type) (_ : Fld E), (∀ a : E, a†=a) ∧ ∃ f : Cplx E → F, Coordinates f

def joinParts (i : F) (z : Cplx (RealPart F)) : F := val z.re + i*val z.im

theorem split_parts {i : F} (sq : i*i = -𝟙) (x : F) :
    ∃ u : Cplx (RealPart F), joinParts i u = x := by
  have sk := forced_skew sq
  let t := Fld.inv (two : F)
  have div : two*t = 𝟙 := mulI two_ne
  have ft := self_conj_inv (by fring [two]) div
  have re : (t*(x+x†))† = t*(x+x†) := by
    rw [cjM,ft,cjA,cjJ,addC x†]
  have im : (t*i*(x† + -x))† = t*i*(x† + -x) := by
    rw [cjM,cjM,ft,sk,cjA,cjJ,cjN]
    fring
  refine ⟨⟨⟨_,re⟩,⟨_,im⟩⟩,?_⟩
  change t*(x+x†) + i*(t*i*(x† + -x)) = x
  calc
    _ = t*(x+x†) + i*i*(t*(x† + -x)) := by fring
    _ = two*t*x := by rw [sq]; fring [two]
    _ = x := by rw [div,one_mul]

theorem unique_parts {i : F} (sq : i*i = -𝟙) (x y : Cplx (RealPart F))
    (eq : joinParts i x = joinParts i y) : x=y := by
  have sk := forced_skew sq
  have minus (u : Cplx (RealPart F)) :
      (joinParts i u)† = val u.re + -(i*val u.im) := by
    unfold joinParts
    rw [cjA,cjM,sk,value_fixed,value_fixed,neg_mul]
  have real (u : Cplx (RealPart F)) :
      joinParts i u + (joinParts i u)† = two*val u.re := by
    rw [minus]
    unfold joinParts
    fring [two]
  have a : val x.re = val y.re := mul_cancel two_ne
    ((real x).symm.trans (by rw [eq,real]))
  have ni : i ≠ 𝟘 := fun z =>
    neg_one_ne_zero (sq.symm.trans (by rw [z,mul_zero]))
  unfold joinParts at eq
  rw [a] at eq
  exact Cplx.ext (val_equal a) (val_equal (mul_cancel ni (add_cancel eq)))

theorem coordinates_of_root (st : StableReturn (compactPoint (F:=F)) negPoint)
    {i : F} (sq : i*i = -𝟙) :
    letI := realField st
    Coordinates (joinParts i) := by
  letI := realField st
  refine ⟨unique_parts sq,split_parts sq,?_,?_,?_,?_,?_,?_⟩
  · change (𝟘 : F) + i*𝟘 = 𝟘
    fring
  · change (𝟙 : F) + i*𝟘 = 𝟙
    fring
  · intro x y
    change (val x.re + val y.re) + i*(val x.im + val y.im) = _
    unfold joinParts
    fring
  · intro x y
    change (val x.re*val y.re + -(val x.im*val y.im)) +
      i*(val x.re*val y.im + val x.im*val y.re) = _
    unfold joinParts
    calc
      _ = (val x.re * val y.re + i*i*(val x.im*val y.im)) +
          i*(val x.re*val y.im + val x.im*val y.re) := by rw [sq]; fring
      _ = _ := by fring
  · intro x
    change -val x.re + i*(-val x.im) = _
    unfold joinParts
    fring
  intro x
  change val x.re + i*(-val x.im) = (val x.re + i*val x.im)†
  rw [cjA,cjM,forced_skew sq,value_fixed,value_fixed]
  fring

#print axioms Coordinates
#print axioms ComplexOverFixed
#print axioms joinParts
#print axioms split_parts
#print axioms unique_parts
#print axioms coordinates_of_root
end Concise.FieldModel.PhaseGrowth
