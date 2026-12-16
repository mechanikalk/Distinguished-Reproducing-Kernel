import NativeQuaternion
import NativeSampling

/-! Positivity witnesses for the real quaternion row. Coordinates are
certified by the involution on the actual completed scalar carrier. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeQuaternion
open NativeCompletedScalarAlgebra
open NativeSampling (Nonneg nonneg_square)
variable {n : Nat}

theorem normSq_eq_sum {p : Q} (hp : RealQ p) :
    normSq p=star p.re*p.re+star p.imI*p.imI+star p.imJ*p.imJ+star p.imK*p.imK := by
  rw [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  rfl

theorem normSq_nonneg {p : Q} (hp : RealQ p) : Nonneg (normSq p) := by
  rw [normSq_eq_sum hp]
  exact .add (.add (.add (.norm _) (.norm _)) (.norm _)) (.norm _)

theorem A_nonneg {x : Vec (n+2)} (hx : Real x) : Nonneg (A x) := normSq_nonneg (hx 0)
theorem B_nonneg {x : Vec (n+2)} (hx : Real x) : Nonneg (B x) := normSq_nonneg (hx 1)
theorem C_square_nonneg {x : Vec (n+2)} (hx : Real x) : Nonneg (C x*C x) :=
  nonneg_square (C_real hx)

theorem contraction_nonneg {x : Vec (n+2)} (hx : Real x) {t : Scalar} (ht : star t=t) :
    Nonneg (A x+2*t*C x+t^2*B x) := by
  rw [← contraction_norm]
  exact normSq_nonneg (real_add (hx 0) (real_scale ht (hx 1)))

/-- The three imaginary components of the ordered product give the slack
in the real two-slot Gram inequality. -/
theorem gram_nonneg {x : Vec (n+2)} (hx : Real x) : Nonneg (A x*B x-C x*C x) := by
  let d := mul (conj (x 0)) (x 1)
  have hd : RealQ d := real_mul (real_conj (hx 0)) (hx 1)
  have hn : normSq d=A x*B x := by
    rw [show d=mul (conj (x 0)) (x 1) from rfl,normSq_mul,normSq_conj]
    rfl
  have hr : d.re=C x := re_conj_mul _ _
  have he : A x*B x-C x*C x=d.imI*d.imI+d.imJ*d.imJ+d.imK*d.imK := by
    rw [← hn,← hr,normSq,dot]
    grind only
  rw [he]
  exact .add (.add (nonneg_square hd.2.1) (nonneg_square hd.2.2.1))
    (nonneg_square hd.2.2.2)

end Concise.NativeQuaternion
