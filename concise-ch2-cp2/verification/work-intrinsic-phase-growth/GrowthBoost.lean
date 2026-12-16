import GrowthTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms ClaudeModel.RingFast
variable {F : Type} [Fld F] {a b : F} {v : Pt F}

/-- A homogeneous boost directed along the arbitrary spatial vector v. -/
def fullBoost (a b : F) (v : Pt F) (x : P3 F) : P3 F :=
  (a*x.1 + h x.2 v, x.2.1 + (x.1 + b*h x.2 v)*v.1, x.2.2 + (x.1 + b*h x.2 v)*v.2)

theorem full_first (a b : F) (v : Pt F) : fullBoost a b v (𝟙,po) = (a,v) := by
  apply Prod.ext
  · xring [fullBoost,h,po]
  apply Prod.ext <;> dsimp only [fullBoost,h,po] <;> xring

theorem full_self (fa : a†=a) (fb : b†=b) (v : Pt F) (x y : P3 F) :
    hh (fullBoost a b v x) y = hh x (fullBoost a b v y) := by
  have adj : hh (fullBoost a b v x) y = hh x (fullBoost a† b† v y) := by
    xring [hh,fullBoost,h]
  rw [fa,fb] at adj
  exact adj

theorem full_adjoint_minus (fa : a†=a) (fb : b†=b) (v : Pt F) (x y : P3 F) :
    hhMinus (fullBoost a b v x) y = hhMinus x (fullBoost a b (sm (-𝟙) v) y) := by
  have adj : hhMinus (fullBoost a b v x) y =
      hhMinus x (fullBoost a† b† (sm (-𝟙) v) y) := by
    xring [hhMinus,fullBoost,h,sm]
  rw [fa,fb] at adj
  exact adj

theorem full_coeff (sq : a*a=𝟙+h v v) (inv : (𝟙+a)*b=𝟙) :
    𝟙 + b*h v v = a := by
  have norm : h v v = a*a + -𝟙 := by rw [sq]; xring
  calc
    _ = 𝟙 + ((𝟙+a)*b)*(a + -𝟙) := by rw [norm]; xring
    _ = a := by rw [inv]; xring

theorem full_radial (sq : a*a=𝟙+h v v) (inv : (𝟙+a)*b=𝟙) (x : P3 F) :
    h (fullBoost a b v x).2 v = a*h x.2 v + x.1*h v v := by
  calc
    _ = (𝟙 + b*h v v)*h x.2 v + x.1*h v v := by xring [fullBoost,h]
    _ = _ := by rw [full_coeff sq inv]

/-- The opposite direction undoes the boost before imposing reality
    of either scalar. -/
theorem full_inverse (sq : a*a=𝟙+h v v) (inv : (𝟙+a)*b=𝟙) (x : P3 F) :
    fullBoost a b (sm (-𝟙) v) (fullBoost a b v x) = x := by
  let z := fullBoost a b v x
  have time : z.1 = a*x.1 + h x.2 v := rfl
  have rev : h z.2 (sm (-𝟙) v) = -(a*h x.2 v + x.1*h v v) := by
    rw [h_sm_right,cjN,cj1,neg_mul,one_mul]
    exact congrArg Neg.neg (full_radial sq inv x)
  have coeff : z.1 + b*h z.2 (sm (-𝟙) v) = x.1 + b*h x.2 v := by
    rw [time,rev]
    calc
      _ = x.1 + b*h x.2 v + (a + -(𝟙 + b*h v v))*x.1 +
          (𝟙 + -((𝟙+a)*b))*h x.2 v := by xring
      _ = _ := by rw [full_coeff sq inv,inv,addN,addN,zero_mul,zero_mul,add0,add0]
  change fullBoost a b (sm (-𝟙) v) z = x
  apply Prod.ext
  · change a*z.1 + h z.2 (sm (-𝟙) v) = x.1
    rw [time,rev]
    calc
      _ = x.1 + (a*a + -(𝟙 + h v v))*x.1 := by xring
      _ = _ := by rw [sq,addN,zero_mul,add0]
  apply Prod.ext
  · change z.2.1 + (z.1 + b*h z.2 (sm (-𝟙) v))*(sm (-𝟙) v).1 = x.2.1
    rw [coeff]
    unfold z
    xring [fullBoost,sm]
  change z.2.2 + (z.1 + b*h z.2 (sm (-𝟙) v))*(sm (-𝟙) v).2 = x.2.2
  rw [coeff]
  unfold z
  xring [fullBoost,sm]

theorem full_negative (fa : a†=a) (fb : b†=b)
    (sq : a*a=𝟙+h v v) (inv : (𝟙+a)*b=𝟙) (x y : P3 F) :
    hhMinus (fullBoost a b v x) (fullBoost a b v y) = hhMinus x y := by
  rw [full_adjoint_minus fa fb,full_inverse sq inv]

#print axioms fullBoost
#print axioms full_first
#print axioms full_self
#print axioms full_adjoint_minus
#print axioms full_coeff
#print axioms full_radial
#print axioms full_inverse
#print axioms full_negative
end Concise.FieldModel.PhaseGrowth
