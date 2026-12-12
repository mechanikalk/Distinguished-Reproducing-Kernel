import NativeJointObservation

/-! The Fano multiplication on one scalar and seven ordered imaginary
coordinates. IsReal singles out the real carrier in the completed field.
The polynomial identities also hold over the full scalar carrier. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeOctonion
open NativeCompletedScalarAlgebra

abbrev Vertical := Fin 7 → Scalar
abbrev Horizontal := Scalar × Vertical

def seven (a b c d e f g : Scalar) : Vertical :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f (fun _ => g))))))

def zeroVec : Vertical := fun _ => 0

def e (t : Scalar) : Horizontal := (t,zeroVec)

def IsReal (x : Horizontal) : Prop := star x.1=x.1 ∧ ∀ i, star (x.2 i)=x.2 i

theorem e_real (t : Scalar) (ht : star t=t) : IsReal (e t) :=
  ⟨ht,fun _ => star_zero⟩

def gram (u v : Vertical) : Scalar :=
  u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3 + u 4*v 4 + u 5*v 5 + u 6*v 6

/-- The oriented triples are (i, i+1, i+3) modulo seven.
The order matches OctonionicBoundaryObstruction.cross. -/
def cross (u v : Vertical) : Vertical := seven
  ((u 1 * v 3 - u 3 * v 1) + (u 4 * v 5 - u 5 * v 4) + (u 2 * v 6 - u 6 * v 2))
  ((u 3 * v 0 - u 0 * v 3) + (u 2 * v 4 - u 4 * v 2) + (u 5 * v 6 - u 6 * v 5))
  ((u 4 * v 1 - u 1 * v 4) + (u 3 * v 5 - u 5 * v 3) + (u 6 * v 0 - u 0 * v 6))
  ((u 0 * v 1 - u 1 * v 0) + (u 5 * v 2 - u 2 * v 5) + (u 4 * v 6 - u 6 * v 4))
  ((u 1 * v 2 - u 2 * v 1) + (u 6 * v 3 - u 3 * v 6) + (u 5 * v 0 - u 0 * v 5))
  ((u 2 * v 3 - u 3 * v 2) + (u 0 * v 4 - u 4 * v 0) + (u 6 * v 1 - u 1 * v 6))
  ((u 3 * v 4 - u 4 * v 3) + (u 1 * v 5 - u 5 * v 1) + (u 0 * v 2 - u 2 * v 0))

def octMul (x y : Horizontal) : Horizontal :=
  (x.1*y.1-gram x.2 y.2, fun i => x.1*y.2 i + y.1*x.2 i + cross x.2 y.2 i)

def octConj (x : Horizontal) : Horizontal := (x.1,fun i => -x.2 i)

def scale (t : Scalar) (x : Horizontal) : Horizontal :=
  (t*x.1,fun i => t*x.2 i)

def normSq (x : Horizontal) : Scalar := x.1^2 + gram x.2 x.2

theorem seven_zero : seven 0 0 0 0 0 0 0 = zeroVec := by
  funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cross_zero_left (v : Vertical) : cross zeroVec v = zeroVec := by
  unfold cross
  refine Eq.trans ?_ seven_zero
  congr 1 <;> simp only [zeroVec] <;> grind only

theorem cross_zero_right (u : Vertical) : cross u zeroVec = zeroVec := by
  unfold cross
  refine Eq.trans ?_ seven_zero
  congr 1 <;> simp only [zeroVec] <;> grind only

theorem cross_neg_self (u : Vertical) : cross (fun i => -u i) u = zeroVec := by
  unfold cross
  refine Eq.trans ?_ seven_zero
  congr 1 <;> grind only

theorem octMul_e_left (x : Horizontal) (t : Scalar) : octMul (e t) x = scale t x := by
  apply Prod.ext
  · simp only [octMul,gram,e,zeroVec,scale]
    grind only
  · funext i
    simp only [octMul,e,cross_zero_left,scale,zeroVec]
    grind only

theorem octMul_e_right (x : Horizontal) (t : Scalar) : octMul x (e t) = scale t x := by
  apply Prod.ext
  · simp only [octMul,gram,e,zeroVec,scale]
    grind only
  · funext i
    simp only [octMul,e,cross_zero_right,scale,zeroVec]
    grind only

theorem octConj_e (t : Scalar) : octConj (e t) = e t := by
  apply Prod.ext
  · rfl
  funext i
  change -(0 : Scalar)=0
  grind only

theorem octConj_involutive (x : Horizontal) : octConj (octConj x)=x := by
  apply Prod.ext
  · rfl
  funext i
  change - -x.2 i=x.2 i
  grind only

theorem octConj_scale (x : Horizontal) (t : Scalar) :
    octConj (scale t x)=scale t (octConj x) := by
  apply Prod.ext
  · rfl
  funext i
  simp only [octConj,scale]
  grind only

theorem normSq_conj (x : Horizontal) : normSq (octConj x)=normSq x := by
  simp only [normSq,gram,octConj]
  grind only

theorem normSq_scale (x : Horizontal) (t : Scalar) :
    normSq (scale t x)=t^2*normSq x := by
  simp only [normSq,gram,scale]
  grind only

theorem conjugate_product (x : Horizontal) :
    octMul (octConj x) x=e (normSq x) := by
  apply Prod.ext
  · simp only [octMul,octConj,normSq,gram,e]
    grind only
  · funext i
    simp only [octMul,octConj,cross_neg_self,e,zeroVec]
    grind only

theorem normSq_real_sum (x : Horizontal) (hx : IsReal x) :
    normSq x = star x.1*x.1 + (star (x.2 0)*x.2 0 + star (x.2 1)*x.2 1 +
      star (x.2 2)*x.2 2 + star (x.2 3)*x.2 3 + star (x.2 4)*x.2 4 +
      star (x.2 5)*x.2 5 + star (x.2 6)*x.2 6) := by
  simp only [normSq,gram,hx.1,hx.2]
  grind only

end Concise.NativeOctonion
