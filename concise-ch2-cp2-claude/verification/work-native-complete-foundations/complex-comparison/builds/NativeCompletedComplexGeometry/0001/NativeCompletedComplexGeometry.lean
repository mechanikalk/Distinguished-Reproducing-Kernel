import NativeCauchyComplexEquivalence
import NativeCompletedDatumBridge

/-! Legacy comparison for the full constructed scalar carrier, not only its
Gaussian subgeometry. The bijection preserves the actual native kernels and
companion on every point and phase. Mathlib/Drk remain comparison dependencies;
no primitive-datum forcing or all-state uniqueness is asserted. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeCompletedComplexGeometry
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex)
open NativeCompletedPointGeometry (Point phaseCompanion pointReflect)

theorem read_zero : readout NativeCauchyScalars.zero=0 := NativeCauchyComplexEquivalence.readout_zero
theorem read_one : readout NativeCauchyScalars.one=1 := NativeCauchyComplexEquivalence.readout_one
theorem read_add (a b : CompletedScalar) : readout (NativeCauchyScalars.add a b)=readout a+readout b :=
  NativeCauchyComplexEquivalence.readout_add a b
theorem read_mul (a b : CompletedScalar) : readout (NativeCauchyScalars.mul a b)=readout a*readout b :=
  NativeCauchyComplexEquivalence.readout_mul a b
theorem read_neg (a : CompletedScalar) : readout (NativeCauchyScalars.neg a)= -readout a :=
  NativeCauchyComplexEquivalence.readout_neg a
theorem read_star (a : CompletedScalar) : readout (NativeCauchyScalars.star a)=star (readout a) :=
  NativeCauchyComplexEquivalence.readout_star a
theorem read_inv (a : CompletedScalar) : readout (NativeCauchyScalarInverse.inverse a)=(readout a)⁻¹ :=
  NativeCauchyComplexEquivalence.readout_inverse a

def pointReadout (x : Point) : Fin 2 → ℂ := ![readout x.1,readout x.2]
def pointFromComplex (z : Fin 2 → ℂ) : Point := (fromComplex (z 0),fromComplex (z 1))

theorem pointReadout_fromComplex (z : Fin 2 → ℂ) : pointReadout (pointFromComplex z)=z := by
  funext i
  fin_cases i <;> simp [pointReadout,pointFromComplex,NativeCauchyComplexEquivalence.readout_fromComplex]

theorem pointFromComplex_readout (x : Point) : pointFromComplex (pointReadout x)=x := by
  apply Prod.ext <;> simp [pointReadout,pointFromComplex,NativeCauchyComplexEquivalence.fromComplex_readout]

def pointEquivalence : Point ≃ (Fin 2 → ℂ) where
  toFun := pointReadout
  invFun := pointFromComplex
  left_inv := pointFromComplex_readout
  right_inv := pointReadout_fromComplex

theorem phaseUnit_iff (delta : CompletedScalar) : NativeCompletedPointGeometry.PhaseUnit delta ↔
    star (readout delta)*readout delta=1 := by
  constructor
  · intro h
    have hh := congrArg readout h
    simpa only [NativeCauchyComplexEquivalence.readout_mul,read_star,NativeCauchyComplexEquivalence.readout_one] using hh
  · intro h
    apply NativeCauchyComplexEquivalence.readout_injective
    change readout (NativeCauchyScalars.star delta*delta)=readout (1 : CompletedScalar)
    rw [NativeCauchyComplexEquivalence.readout_mul,read_star,NativeCauchyComplexEquivalence.readout_one]
    exact h

theorem kernel_readout (face : Bool) (z w : Point) :
    readout (NativeJointGenericSentence.kernel (Index := Unit) NativeCompletedDatumBridge.scalarOps face z w)=
      Drk.FPL.KernelJetCarrier.kernel face 3 (pointReadout z) (pointReadout w) := by
  cases face <;>
    simp [NativeJointGenericSentence.kernel,NativeCompletedDatumBridge.scalarOps,
      Drk.FPL.KernelJetCarrier.kernel,Drk.FPL.KernelJetCarrier.overlap,Fin.sum_univ_two,
      pointReadout,read_add,read_mul,read_neg,read_star,read_inv,
      NativeCauchyComplexEquivalence.readout_one,pow_succ,sub_eq_add_neg]

theorem companion_readout (delta : CompletedScalar) (x : Point) :
    pointReadout (phaseCompanion delta x)=
      Drk.FPL.CarriedAnchorFrame.companion (readout delta) (pointReadout x) := by
  funext i
  fin_cases i <;>
    simp [pointReadout,phaseCompanion,Drk.FPL.CarriedAnchorFrame.companion,
      NativeCauchyComplexEquivalence.readout_mul,NativeCauchyComplexEquivalence.readout_neg,read_star,neg_mul]

theorem reflection_readout (x : Point) : pointReadout (pointReflect x)=
    ![(pointReadout x) 0,-(pointReadout x) 1] := by
  funext i
  fin_cases i <;> simp [pointReadout,pointReflect,NativeCauchyComplexEquivalence.readout_neg]

end Concise.NativeCompletedComplexGeometry
