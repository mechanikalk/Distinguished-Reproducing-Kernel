import NativeSelectedFrame
import NativeCauchyComplexEquivalence
import Concise.ChartAdmission

/-! Comparison with the original complex chart. The strict rational margin
on representatives describes exactly the open unit ball under readout.
All dimensions and both faces are compared before imposing selection. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeChartComparison
open Filter
open scoped Topology BigOperators
open NativeCauchyComplexEquivalence
open NativeCauchyScalars (CompletedScalar Sequence)
open NativeSelection (Vec)
open Drk.FPL.KernelJetCarrier (overlap kernel)
open Drk.FPL.CommutatorSelection (pairBlock tangentGenerator)
variable {m : Nat}

theorem tendsto_real (f : Sequence) :
    Tendsto (fun n => ((f.values n).re : ℝ)) atTop
      (𝓝 (readout (NativeCauchyScalars.ofSequence f)).re) :=
  (Complex.continuous_re.tendsto _).comp (NativeCauchyComplexLimits.tendsto_limit f)

theorem below_one_iff (a : CompletedScalar) :
    NativeSelection.BelowOne a ↔ (readout a).re < 1 := by
  constructor
  · rintro ⟨f,rfl,b,hb,N,hN⟩
    have h : (readout (NativeCauchyScalars.ofSequence f)).re ≤ (b : ℝ) := by
      apply le_of_tendsto (tendsto_real f)
      exact eventually_atTop.mpr ⟨N,fun n hn => by exact_mod_cast hN n hn⟩
    exact lt_of_le_of_lt h (by exact_mod_cast hb)
  · intro h
    obtain ⟨b,hb,hb1⟩ := exists_rat_btwn h
    obtain ⟨f,hf⟩ := Quotient.exists_rep a
    change NativeCauchyScalars.ofSequence f=a at hf
    rw [← hf] at hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_real f).eventually (gt_mem_nhds hb))
    refine ⟨f,hf,b,by exact_mod_cast hb1,N,fun n hn => ?_⟩
    exact_mod_cast le_of_lt (hN n hn)

def readVec (x : Vec m) : ChartAdmission.Coordinate m := fun i => readout (x i)
def liftVec (x : ChartAdmission.Coordinate m) : Vec m := fun i => fromComplex (x i)

theorem read_lift (x : ChartAdmission.Coordinate m) : readVec (liftVec x) = x :=
  funext fun i => readout_fromComplex (x i)

theorem lift_read (x : Vec m) : liftVec (readVec x) = x :=
  funext fun i => fromComplex_readout (x i)

def vecEquiv (m : Nat) : Vec m ≃ ChartAdmission.Coordinate m :=
  ⟨readVec,liftVec,lift_read,read_lift⟩

theorem read_sub (x y : CompletedScalar) : readout (x-y) = readout x - readout y := by
  change readout (x + -y) = _
  rw [readout_add,readout_neg,sub_eq_add_neg]

theorem read_pow (x : CompletedScalar) (n : Nat) : readout (x^n) = readout x ^ n := by
  induction n with
  | zero => exact readout_one.trans (pow_zero _).symm
  | succ n ih =>
    change readout (x^n*x) = _
    rw [readout_mul,ih,pow_succ]

theorem read_sum (x : Vec m) : readout (NativeSelection.sum m x) = ∑ i, readout (x i) := by
  induction m with
  | zero => simpa only [NativeSelection.sum,Finset.univ_eq_empty,Finset.sum_empty] using readout_zero
  | succ n ih => rw [NativeSelection.sum,readout_add,ih,Fin.sum_univ_succ]

theorem read_overlap (x y : Vec m) :
    readout (NativeSelection.overlap x y) = overlap (readVec x) (readVec y) := by
  unfold NativeSelection.overlap
  rw [read_sum]
  simp only [readout_mul,NativeCompletedScalarAlgebra.star,readout_star,overlap,readVec]

theorem read_kernel (face : Bool) (x y : Vec m) :
    readout (NativeSelection.kernel face x y) = kernel face (m+1) (readVec x) (readVec y) := by
  cases face <;> simp [NativeSelection.kernel,NativeSelection.profile,readout_inverse,read_pow,
    readout_add,read_sub,readout_one,read_overlap,kernel]

theorem self_overlap (x : Vec m) :
    readout (NativeSelection.overlap x x) = ((∑ i, Complex.normSq (readVec x i) : ℝ) : ℂ) := by
  rw [read_overlap]
  simp [overlap,Complex.mul_conj]

theorem unit_iff (u : Vec m) :
    NativeSelection.overlap u u=1 ↔ ∑ i, Complex.normSq (readVec u i) = 1 := by
  rw [← readout_injective.eq_iff,self_overlap,readout_one]
  exact_mod_cast Iff.rfl

theorem chart_iff (face : Bool) (x : Vec m) :
    NativeSelection.Chart face x ↔ FourFamilySelection.ChartDomain face (readVec x) := by
  unfold NativeSelection.Chart FourFamilySelection.ChartDomain
  rw [below_one_iff,self_overlap,Complex.ofReal_re]

def chartEquiv (face : Bool) (m : Nat) :
    NativeSelection.ChartPoint face m ≃ ChartAdmission.ChartPoint face m where
  toFun x := ⟨readVec x.val,(chart_iff _ _).mp x.property⟩
  invFun x := ⟨liftVec x.val,(chart_iff _ _).mpr (by rw [read_lift]; exact x.property)⟩
  left_inv x := Subtype.ext (lift_read x.val)
  right_inv x := Subtype.ext (read_lift x.val)

theorem canonical_readout (face : Bool) (x y : NativeSelection.ChartPoint face m) :
    readout (NativeSelection.canonical face m x y) =
      ChartAdmission.canonical face m (chartEquiv face m x) (chartEquiv face m y) :=
  read_kernel face x.val y.val

theorem read_pairTrace (u v : Vec m) :
    readout (NativeSelection.pairTrace u v) = (pairBlock (readVec u) (readVec v)).trace := by
  unfold NativeSelection.pairTrace
  rw [read_sum]
  simp only [read_sub,readout_mul,NativeCompletedScalarAlgebra.star,readout_star,Matrix.trace,
    Matrix.diag,pairBlock,readVec]

theorem read_trace (u v : Vec m) :
    readout (NativeSelection.generatorTrace u v) = (tangentGenerator (readVec u) (readVec v)).trace := by
  unfold NativeSelection.generatorTrace
  rw [read_sum]
  simp only [readout_add,read_sub,readout_mul,NativeCompletedScalarAlgebra.star,readout_star,
    read_pairTrace,tangentGenerator,Matrix.trace,Matrix.diag,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one,pairBlock,readVec]

theorem trace_iff (u v : Vec m) :
    NativeSelection.generatorTrace u v = 0 ↔ (tangentGenerator (readVec u) (readVec v)).trace = 0 := by
  rw [← readout_injective.eq_iff,read_trace,readout_zero]

theorem read_generator (u v x : Vec m) :
    readVec (NativeSelection.generator u v x) =
      (tangentGenerator (readVec u) (readVec v)).mulVec (readVec x) := by
  rw [tangentGenerator,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Drk.FPL.CommutatorSelection.pairBlock_mulVec]
  funext i
  change readout (NativeSelection.overlap x v * u i - NativeSelection.overlap x u * v i +
    NativeSelection.pairTrace u v * x i) = _
  rw [readout_add,read_sub,readout_mul,readout_mul,readout_mul,read_overlap,read_overlap,read_pairTrace]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,overlap,readVec,mul_comm]

end Concise.NativeChartComparison
