import NativeMeasureSampling
import NativeQuaternionPositive
import Drk.Papers.NoFreeParameters.QuaternionicCompactFrameRestriction

/-! Ordered coordinate comparison for the complete ambient quaternionic
kernel. The finite coordinate set may be enumerated in any order. The
star-fixed locus is in bijection with all original Hamilton quaternions. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeMeasureQuaternion
open Quaternion
open NativeMeasure
open NativeCompletedScalarAlgebra (Scalar)
open NativeCauchyComplexEquivalence (readout readout_injective)
open NativeQuaternion (Q Vec RealQ)
open Drk.FPL.QuaternionicCompactFrameRestriction (ambientPair ambientKernel)
universe u
variable {ι : Type u} {m : Nat}

def liftQ (q : ℍ) : Q := ⟨ofReal q.re,ofReal q.imI,ofReal q.imJ,ofReal q.imK⟩
def readQ (q : Q) : ℍ :=
  ⟨(readout q.re).re,(readout q.imI).re,(readout q.imJ).re,(readout q.imK).re⟩

theorem liftQ_real (q : ℍ) : RealQ (liftQ q) :=
  ⟨ofReal_fixed _,ofReal_fixed _,ofReal_fixed _,ofReal_fixed _⟩

theorem read_lift (q : ℍ) : readQ (liftQ q)=q := by
  simp only [readQ,liftQ,readout_ofReal,Complex.ofReal_re]
  rfl

theorem ofReal_readout {a : Scalar} (h : NativeCompletedScalarAlgebra.star a=a) :
    ofReal (readout a).re=a := by
  obtain ⟨r,rfl⟩ := (fixed_iff a).mp h
  rw [readout_ofReal,Complex.ofReal_re]

theorem lift_read {q : Q} (hq : RealQ q) : liftQ (readQ q)=q := by
  apply NativeQuaternion.ext
  · exact ofReal_readout hq.1
  · exact ofReal_readout hq.2.1
  · exact ofReal_readout hq.2.2.1
  · exact ofReal_readout hq.2.2.2

theorem lift_zero : liftQ 0=NativeQuaternion.zero := by
  simp only [liftQ,re_zero,imI_zero,imJ_zero,imK_zero,ofReal_zero]
  rfl

theorem lift_add (p q : ℍ) :
    liftQ (p+q)=NativeQuaternion.add (liftQ p) (liftQ q) := by
  simp only [liftQ,re_add,imI_add,imJ_add,imK_add,ofReal_add]
  rfl

theorem lift_mul (p q : ℍ) :
    liftQ (p*q)=NativeQuaternion.mul (liftQ p) (liftQ q) := by
  simp only [liftQ,re_mul,imI_mul,imJ_mul,imK_mul,ofReal_mul,ofReal_add,ofReal_sub]
  rfl

theorem lift_conj (p : ℍ) : liftQ (star p)=NativeQuaternion.conj (liftQ p) := by
  simp only [liftQ,re_star,imI_star,imJ_star,imK_star,ofReal_neg]
  rfl

theorem lift_scale (a : ℝ) (p : ℍ) :
    liftQ (a • p)=NativeQuaternion.scale (ofReal a) (liftQ p) := by
  simp only [liftQ,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul,ofReal_mul]
  rfl

theorem lift_normSq (p : ℍ) : ofReal (normSq p)=NativeQuaternion.normSq (liftQ p) := by
  rw [normSq_def']
  simp only [sq,ofReal_mul,ofReal_add]
  rfl

def row (σ : Fin m ≃ ι) (x : ι → ℍ) : Vec m := fun i => liftQ (x (σ i))
def unrow (σ : Fin m ≃ ι) (x : Vec m) : ι → ℍ := fun i => readQ (x (σ.symm i))

theorem row_real (σ : Fin m ≃ ι) (x : ι → ℍ) : NativeQuaternion.Real (row σ x) :=
  fun _ => liftQ_real _

theorem row_unrow (σ : Fin m ≃ ι) (x : Vec m) (hx : NativeQuaternion.Real x) :
    row σ (unrow σ x)=x := by
  funext i
  rw [row,unrow,σ.symm_apply_apply,lift_read (hx i)]

theorem unrow_row (σ : Fin m ≃ ι) (x : ι → ℍ) : unrow σ (row σ x)=x := by
  funext i
  rw [unrow,row,σ.apply_symm_apply,read_lift]

def rowEquiv (σ : Fin m ≃ ι) : (ι → ℍ) ≃ {x : Vec m // NativeQuaternion.Real x} where
  toFun x := ⟨row σ x,row_real σ x⟩
  invFun x := unrow σ x.val
  left_inv := unrow_row σ
  right_inv x := Subtype.ext (row_unrow σ x.val x.property)

theorem lift_fin_pair (x y : Fin m → ℍ) :
    liftQ (∑ i, x i * star (y i)) =
      NativeQuaternion.pair (fun i => liftQ (x i)) (fun i => liftQ (y i)) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,lift_zero]
    rfl
  | succ m ih =>
    rw [Fin.sum_univ_succ,lift_add,lift_mul,lift_conj,
      ih (fun i => x i.succ) (fun i => y i.succ)]
    rfl

variable [Fintype ι]

theorem lift_pair (σ : Fin m ≃ ι) (x y : ι → ℍ) :
    liftQ (ambientPair x y)=NativeQuaternion.pair (row σ x) (row σ y) := by
  rw [ambientPair,← Equiv.sum_comp σ (fun i => x i * star (y i))]
  exact lift_fin_pair (fun i => x (σ i)) (fun i => y (σ i))

theorem lift_kernel (σ : Fin m ≃ ι) (x y : ι → ℍ) :
    liftQ (ambientKernel x y)=NativeQuaternion.kernel (row σ x) (row σ y) := by
  rw [ambientKernel,lift_scale,lift_normSq,lift_pair σ]
  rfl

theorem lift_product (σ : Fin m ≃ ι) (p x q : ι → ℍ) :
    liftQ (ambientKernel p x * ambientKernel x q) =
      NativeQuaternion.product (row σ p) (row σ x) (row σ q) := by
  rw [lift_mul,lift_kernel σ,lift_kernel σ]
  rfl

end Concise.NativeMeasureQuaternion
