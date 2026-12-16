import SixOrbit
import EscapeSquares

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld Escape

/-- A natural number bounds the square, with a square witnessing the gap. -/
def Limited (x : Ground) := ∃ n, IsSquare (num n + -(x*x))

theorem limited_add (a b : Ground) (ha : Limited a) (hb : Limited b) :
    Limited (a+b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨(m+n)+(m+n),?_⟩
  rw [cast_add,cast_add]
  have eq : (num m + num n) + (num m + num n) + -((a+b)*(a+b)) =
      ((num m + -(a*a)) + (num n + -(b*b))) +
      ((num m + -(a*a)) + (num n + -(b*b))) + (a + -b)*(a + -b) := by fring
  rw [eq]
  exact sq_add (sq_add (sq_add hm hn) (sq_add hm hn)) sq_prod

theorem limited_mul (a b : Ground) (ha : Limited a) (hb : Limited b) :
    Limited (a*b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m*n,?_⟩
  rw [cast_mul]
  have eq : num m * num n + -(a*b*(a*b)) =
      (num m + -(a*a))*num n + (a*a)*(num n + -(b*b)) := by fring
  rw [eq]
  exact sq_add (sq_mul hm (sq_num n)) (sq_mul sq_prod hn)

theorem limited_root (x y : Ground) (hx : Limited x) (sq : y*y=𝟙+x*x) :
    Limited y := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n+1,?_⟩
  rw [cast_add,cast_one,sq,show num n + 𝟙 + -(𝟙+x*x) = num n + -(x*x) by fring]
  exact hn

theorem limited_upper {x : Ground} (h : Limited x) : ∃ n, IsSquare (num n + -x) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  rw [cast_add,cast_one]
  have nz : (𝟙:Ground) + 𝟙 ≠ 𝟘 := two_ne
  have eq : (𝟙 + 𝟙)*(num n + 𝟙 + -x) =
      (num n + -(x*x)) + num n + (x + -𝟙)*(x + -𝟙) + 𝟙 := by fring
  have cancel := inv_cancel (mulI nz) (num n + 𝟙 + -x)
  rw [eq] at cancel
  exact cancel ▸ sq_mul (sq_inv (sq_add sq_one sq_one) nz)
    (sq_add (sq_add (sq_add hn (sq_num n)) sq_prod) sq_one)

#print axioms Limited
#print axioms limited_add
#print axioms limited_mul
#print axioms limited_root
#print axioms limited_upper
end Concise.FieldModel.PhaseGrowth
