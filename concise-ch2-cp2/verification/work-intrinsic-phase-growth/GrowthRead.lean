import SixOrbit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms ClaudeModel.RingFast
variable {F : Type} [Fld F]

theorem chart_inverse {a b : F} (prod : a*b = 𝟙) : chartInv b = a := by
  have nb : b ≠ 𝟘 := by
    intro eq
    rw [eq,mul_zero] at prod
    exact Fld.one_ne_zero prod.symm
  rw [chartInv_nonzero nb]
  exact mul_cancel nb ((mulI nb).trans ((mulC b a).trans prod).symm)

theorem chart_involutive (a : F) : chartInv (chartInv a) = a := by
  rcases Fld.dec a 𝟘 with z|nz
  · rw [z,chartInv_zero,chartInv_zero]
  exact chart_inverse (by rw [chartInv_nonzero nz,mulI nz])

theorem chart_read {a b : F} (na : a ≠ 𝟘) : chartInv b = a ↔ a*b = 𝟙 := by
  refine ⟨?_,chart_inverse⟩
  intro eq
  have val : b = chartInv a := (chart_involutive b).symm.trans (congrArg chartInv eq)
  rw [val,chartInv_nonzero na,mulI na]

/- The remaining quadratic factor of the difference of two cubes
   is half the sum of the squares of a, b and a+b. -/
theorem fixed_cube {a b : F} (fa : a† = a) (fb : b† = b)
    (cube : cu a = cu b) : a = b := by
  rcases Fld.dec (a*a+a*b+b*b) 𝟘 with z|nz
  · obtain ⟨t,ht⟩ := Fld.pyth a b
    have norm : t*t† = a*a† + b*b† := ht
    have vanish : t*t† + (a+b)*(a+b)† = 𝟘 := by
      rw [norm,cjA,fa,fb]
      calc
        _ = two*(a*a+a*b+b*b) := by xring [two]
        _ = 𝟘 := by rw [z,mul_zero]
    have nt := (Fld.aniso t (a+b) vanish).1
    rw [nt,zero_mul] at norm
    obtain ⟨ea,eb⟩ := Fld.aniso a b norm.symm
    exact ea.trans eb.symm
  apply mul_cancel nz
  calc
    _ = cu a + -(cu b) + (a*a+a*b+b*b)*b := by xring [cu]
    _ = _ := by rw [cube,addN,zero_add]

theorem read_squares {a b : F}
    (pos : cu (𝟙+a) = cu (𝟙+b)) (neg : cu (𝟙 + -a) = cu (𝟙 + -b)) :
    a*a = b*b := by
  apply mul_cancel six_ne
  calc
    _ = cu (𝟙+a) + cu (𝟙 + -a) + -two := by xring [cu,six,two,three]
    _ = cu (𝟙+b) + cu (𝟙 + -b) + -two := by rw [pos,neg]
    _ = _ := by xring [cu,six,two,three]

/- The pair of readings recovers a self-adjoint reference value
   even if the comparison value is not known to be self-adjoint. -/
theorem fixed_read {x y a b : Pt F} (fix : (h x y)† = h x y)
    (pos : compactPoint a b = compactPoint x y)
    (neg : chartInv (kkMinus (up a) (up b)) = chartInv (kkMinus (up x) (up y))) :
    h a b = h x y := by
  have plus : cu (𝟙 + h a b) = cu (𝟙 + h x y) := congrArg Prod.fst pos
  have minus := congrArg chartInv neg
  rw [chart_involutive,chart_involutive,kkMinus,kkMinus,hyperbolic_chart,hyperbolic_chart] at minus
  rcases SixPhase.square_cases (read_squares plus minus) with eq|opp
  · exact eq
  apply add_cancel (a:=𝟙)
  exact fixed_cube (by rw [opp,cjA,cj1,cjN,fix]) (by rw [cjA,cj1,fix]) plus

theorem read_diag_fixed (x : Pt F) : (h x x)† = h x x := by
  fring [h]

theorem read_diag_positive (x : Pt F) : 𝟙 + h x x ≠ 𝟘 := by
  obtain ⟨t,ht⟩ := Fld.pyth x.1 x.2
  have norm : t*t† = h x x := ht
  intro eq
  have nz : (𝟙 : F)*𝟙† + t*t† = 𝟘 := by rw [cj1,one_mul,norm,eq]
  exact Fld.one_ne_zero (Fld.aniso 𝟙 t nz).1

theorem diagonal_read (x y : Pt F) :
    (chartInv (kkMinus (up y) (up y)), (𝟘 : F)) = compactPoint x x ↔
      (𝟙 + h x x) * (𝟙 + -(h y y)) = 𝟙 := by
  let a := 𝟙 + h x x
  let b := 𝟙 + -(h y y)
  have na : a ≠ 𝟘 := read_diag_positive x
  have read := chart_read (b:=cu b) (a:=cu a) (mul_ne (mul_ne na na) na)
  have prod : cu a * cu b = cu (a*b) := by xring [cu]
  have fixed : (a*b)† = a*b := by
    unfold a b
    rw [cjM,cjA,cjA,cj1,cjN,read_diag_fixed,read_diag_fixed]
  have one : cu (𝟙 : F) = 𝟙 := by rw [cu,one_mul,one_mul]
  rw [kkMinus,hyperbolic_chart]
  change (chartInv (cu b), (𝟘 : F)) = (cu a,𝟘) ↔ a*b = 𝟙
  constructor
  · intro eq
    have unit := read.mp (congrArg Prod.fst eq)
    exact fixed_cube fixed cj1 (prod.symm.trans (unit.trans one.symm))
  intro eq
  exact pair_eq (read.mpr (by rw [prod,eq,one])) rfl

#print axioms chart_inverse
#print axioms chart_involutive
#print axioms chart_read
#print axioms fixed_cube
#print axioms read_squares
#print axioms fixed_read
#print axioms read_diag_fixed
#print axioms read_diag_positive
#print axioms diagonal_read
end Concise.FieldModel.PhaseGrowth
