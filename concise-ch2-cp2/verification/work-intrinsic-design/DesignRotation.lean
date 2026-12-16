import ClaudeDesign

/- A Householder reflection with normal vector (1,2,3).
   Each entry is a rational combination of the original coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld RingFast
variable {F : Type} [Fld F]

def seven : F := six + 𝟙

def rotate (x : P3 F) : P3 F :=
  ((six*x.1 + -(two*x.2.1) + -(three*x.2.2))*Fld.inv seven,
   (-(two*x.1) + three*x.2.1 + -(six*x.2.2))*Fld.inv seven,
   (-(three*x.1) + -(six*x.2.1) + -(two*x.2.2))*Fld.inv seven)

theorem seven_ne : (seven : F) ≠ 𝟘 := by
  obtain ⟨t,ht⟩ := Fld.pyth (𝟙 : F) 𝟙
  obtain ⟨u,hu⟩ := Fld.pyth (two : F) t
  have ht' : t * t† = (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† := ht
  have hu' : u * u† = two * two† + t * t† := hu
  have sum : u * u† + 𝟙 * 𝟙† = (seven : F) := by
    rw [hu',ht']
    xring [seven,six,two,three]
  intro bad
  exact Fld.one_ne_zero (Fld.aniso u 𝟙 (sum.trans bad)).2

theorem rotate_rotate (x : P3 F) : rotate (rotate x) = x := by
  have h : (seven : F) * Fld.inv seven = 𝟙 := mulI seven_ne
  have cancel (a : F) : seven * Fld.inv seven * (seven * Fld.inv seven) * a = a := by
    rw [h,one_mul,one_mul]
  refine Prod.ext (Eq.trans ?_ (cancel x.1))
    (Prod.ext (Eq.trans ?_ (cancel x.2.1)) (Eq.trans ?_ (cancel x.2.2)))
  all_goals xring [rotate,seven,six,two,three]

theorem rotate_hh (x y : P3 F) : hh (rotate x) (rotate y) = hh x y := by
  have h : (seven : F) * Fld.inv seven = 𝟙 := mulI seven_ne
  have eq : hh (rotate x) (rotate y) =
      (seven * Fld.inv seven) * (seven * Fld.inv seven)† * hh x y := by
    xring [hh,rotate,seven,six,two,three]
  rw [eq,h,cj1,one_mul,one_mul]

#print axioms seven
#print axioms rotate
#print axioms seven_ne
#print axioms rotate_rotate
#print axioms rotate_hh
end Concise.ClaudeModel.Design
