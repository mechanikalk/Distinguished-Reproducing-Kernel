import ReturnTransverseLabAlgebra

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab

variable {F : Type} [Skew F]

variable {i : F}

/-- Polarization of the normality identity has no commutativity premise. -/
theorem normal_cross (x y : F) :
    x*y⁎ + y*x⁎ = y⁎*x + x⁎*y := by
  have norm (v : F) : v*v⁎=v⁎*v := Skew.normal v
  have eq : (x+y)*(x+y)⁎ = (x+y)⁎*(x+y) := Skew.normal _
  rw [cjA,add_mul,add_mul,mulD,mulD,mulD,mulD,
    addA (x*x⁎),addA (x⁎*x),norm x,norm y] at eq
  have tail := add_cancel eq
  rw [← addA,← addA,addC (x*y⁎ + y*x⁎),addC (x⁎*y + y⁎*x)] at tail
  exact (add_cancel tail).trans (addC _ _)

theorem normal_cancel (ne : i ≠ i⁎) {a b c d : F}
    (r : a+b=c+d) (s : a*i⁎ + b*i = c*i⁎ + d*i) : a=c := by
  have live : i⁎ + -i ≠ 𝟬 := fun z => ne (neg_inj (neg_unique z))
  have step (u v : F) : (u+v)*i + u*(i⁎ + -i) = u*i⁎ + v*i := by
    rw [add_mul,mulD,mul_neg,addC (u*i + v*i),addA,
      ← addA (-(u*i)),neg_add,zero_add]
  apply cancel_right live
  apply add_cancel (a:=(a+b)*i)
  rw [step,r,step,s]

/-- A central scalar differing from its adjoint forces all products
to commute. Polarize at x+y and x+i*y and cancel i⁎-i. -/
theorem central_nonreal (comm : ∀ a : F, a*i=i*a) (ne : i ≠ i⁎) (x y : F) :
    x*y=y*x := by
  have adj (a : F) : i⁎*a=a*i⁎ := by
    have eq : (a⁎*i)⁎=(i*a⁎)⁎ := congrArg _ (comm a⁎)
    rw [cjM,cjM,cjJ] at eq
    exact eq
  have cross (v : F) : x*v⁎=v⁎*x := by
    have eq := normal_cross x (i*v)
    rw [cjM,← mulA x v⁎,mulA i v,← comm (v*x⁎),
      mulA v⁎ i⁎ x,adj x,← mulA v⁎ x,← mulA x⁎,comm x⁎,mulA i x⁎,
      ← comm (x⁎*v)] at eq
    exact normal_cancel ne (normal_cross x v) eq
  have done := cross y⁎
  rw [cjJ] at done
  exact done

#print axioms normal_cross
#print axioms normal_cancel
#print axioms central_nonreal
end Concise.TransverseLab
