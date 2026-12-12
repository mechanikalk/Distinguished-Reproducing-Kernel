import NativeMeasureSampling
import NativeOctonionAlgebra
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn

/-! Coordinate comparison with the literal Fano carrier. The map transports
the seven ordered cross components, the full product, conjugation, squared
norm and the norm-weighted compact affine kernel. -/
noncomputable section
set_option maxHeartbeats 2800000
namespace Concise.NativeMeasureOctonion
open NativeMeasure
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicWeightedCubicMeasure (normSq kernel)

def liftVec (u : Vertical) : NativeOctonion.Vertical := fun i => ofReal (u i)
def lift (x : Horizontal) : NativeOctonion.Horizontal := (ofReal x.1,liftVec x.2)

theorem lift_real (x : Horizontal) : NativeOctonion.IsReal (lift x) :=
  ⟨ofReal_fixed _,fun _ => ofReal_fixed _⟩

theorem lift_range (x : NativeOctonion.Horizontal) :
    (∃ q, lift q=x) ↔ NativeOctonion.IsReal x := by
  constructor
  · rintro ⟨q,rfl⟩
    exact lift_real q
  · intro h
    obtain ⟨a,ha⟩ := (fixed_iff _).mp h.1
    choose v hv using fun i => (fixed_iff _).mp (h.2 i)
    exact ⟨(a,v),Prod.ext ha (funext hv)⟩

theorem ofReal_inj {a b : ℝ} (h : ofReal a=ofReal b) : a=b := by
  have he := congrArg NativeCauchyComplexEquivalence.readout h
  rw [readout_ofReal,readout_ofReal] at he
  exact Complex.ofReal_injective he

theorem lift_injective : Function.Injective lift := by
  intro x y h
  exact Prod.ext (ofReal_inj (congrArg Prod.fst h))
    (funext fun i => ofReal_inj (congrFun (congrArg Prod.snd h) i))

theorem lift_e (t : ℝ) : lift (t,0)=NativeOctonion.e (ofReal t) :=
  Prod.ext rfl (funext fun _ => ofReal_zero)

theorem lift_gram (u v : Vertical) :
    ofReal (gram u v)=NativeOctonion.gram (liftVec u) (liftVec v) := by
  have he : gram u v = u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3 +
      u 4*v 4 + u 5*v 5 + u 6*v 6 := by
    simp [gram,Fin.sum_univ_succ]
    ring
  rw [he]
  simp only [ofReal_add,ofReal_mul,NativeOctonion.gram,liftVec]

theorem lift_cross (u v : Vertical) :
    liftVec (cross u v)=NativeOctonion.cross (liftVec u) (liftVec v) := by
  funext i
  fin_cases i <;>
    simp [liftVec,cross,Matrix.vecHead,Matrix.vecTail,ofReal_add,ofReal_sub,ofReal_mul,
      NativeOctonion.cross,NativeOctonion.seven]

theorem lift_mul (x y : Horizontal) :
    lift (octMul x y)=NativeOctonion.octMul (lift x) (lift y) := by
  apply Prod.ext
  · change ofReal (x.1*y.1-gram x.2 y.2)=_
    rw [ofReal_sub,ofReal_mul,lift_gram]
    rfl
  · funext i
    change ofReal (x.1*y.2 i + y.1*x.2 i + cross x.2 y.2 i)=_
    rw [ofReal_add,ofReal_add,ofReal_mul,ofReal_mul,
      show ofReal (cross x.2 y.2 i)=_ from congrFun (lift_cross x.2 y.2) i]
    rfl

theorem lift_conj (x : Horizontal) :
    lift (octConj x)=NativeOctonion.octConj (lift x) :=
  Prod.ext rfl (funext fun _ => ofReal_neg _)

theorem lift_normSq (x : Horizontal) : ofReal (normSq x)=NativeOctonion.normSq (lift x) := by
  rw [normSq,ofReal_add,ofReal_pow,lift_gram]
  rfl

theorem lift_scale (t : ℝ) (x : Horizontal) :
    lift (t • x)=NativeOctonion.scale (ofReal t) (lift x) :=
  Prod.ext (ofReal_mul _ _) (funext fun _ => ofReal_mul _ _)

theorem lift_shift (x : Horizontal) :
    lift ((1,0)+x)=NativeOctonion.shift (lift x) := by
  rw [show ((1,0):Horizontal)+x=(1+x.1,x.2) from Prod.ext rfl (zero_add _)]
  simp only [lift,ofReal_add,ofReal_one,NativeOctonion.shift]

theorem lift_kernel (x y : Horizontal) :
    lift (kernel x y)=NativeOctonion.kernel (lift x) (lift y) := by
  unfold kernel
  dsimp only
  rw [lift_scale,lift_normSq,lift_shift,lift_mul,lift_conj]
  rfl

theorem lift_ordered (x z y : Horizontal) :
    lift (octMul (kernel x z) (kernel z y))=
      NativeOctonion.octMul (NativeOctonion.kernel (lift x) (lift z))
        (NativeOctonion.kernel (lift z) (lift y)) := by
  rw [lift_mul,lift_kernel,lift_kernel]

end Concise.NativeMeasureOctonion
