import OrderProduct
import OrderSign
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]
open Quadratic (norm norm_ne mul_ne factor_zero sq_zero)
variable {a b c d : F}

/- If the first summand is nonzero, divide through by it. The
   formula for the reciprocal uses the nonvanishing quadratic norm.
   A negative reciprocal would give a nonnegative product equal to -1. -/
theorem cone_add (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → Cone D (a+c) (b+d) := by
  intro x y
  by_cases nz : a=𝟘 ∧ b=𝟘
  · rw [nz.1,nz.2,zero_add,zero_add]
    exact y
  let r := inv (norm D.d a b)
  let u := a*r
  let v := -b*r
  have f : a*u + D.d*(b*v) = 𝟙 := by
    calc
      _ = norm D.d a b * r := by unfold u v; bring_nf [norm]
      _ = 𝟙 := mulI (norm_ne D.nonsquare (fun ha hb => nz ⟨ha,hb⟩))
  have g : a*v + b*u = 𝟘 := by unfold u v; bring_nf
  have p : Cone D u v := by
    rcases cone_total s D u v with w|w
    · exact w
    have neg := cone_mul s D x w
    rw [show a * -u + D.d*(b * -v) = -(a*u+D.d*(b*v)) by bring_nf,
        show a * -v + b * -u = -(a*v+b*u) by bring_nf,f,g,neg_zero] at neg
    exact (one_ne_zero (opposite_zero nn_one ((cone_emb D _).mp neg))).elim
  have z := cone_mul s D x (cone_succ s D (cone_mul s D p y))
  have h : a*(𝟙+(u*c+D.d*(v*d)))+D.d*(b*(u*d+v*c)) = a+c := by
    calc
      _ = a+(a*u+D.d*(b*v))*c+D.d*((a*v+b*u)*d) := by bring_nf
      _ = _ := by rw [f,g]; bring_nf
  have k : a*(u*d+v*c)+b*(𝟙+(u*c+D.d*(v*d))) = b+d := by
    calc
      _ = b+(a*u+D.d*(b*v))*d+(a*v+b*u)*c := by bring_nf
      _ = _ := by rw [f,g]; bring_nf
  rw [h,k] at z
  exact z

#print axioms cone_add
end Concise.FieldModel.Ordered
