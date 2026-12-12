import NativeSelectedEvents

/-! Joint determination of the signed rule and the calibrated arithmetic.
The candidate operations have no field laws in their type. Their geometric
equations determine them, and re-evaluation gives exactly the input kernels.
The point carrier, calibrated axes and original native sentence remain fixed. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeGeometricFixedPoint
open NativeAxisConstruction
open NativeKernelProjection
open NativeSelectedEvents (Visible visible_iff)
open NativeCompletedPointGeometry (Point pointNorm)
open NativeJointSigned (Family Specified selected selected_specified specified_eq_selected)
open NativeSelection (point diagonal joint_diagonal overlap_pairing foot_iff)
variable {I : Type}

structure Arithmetic where
  base : Mark
  one : Mark
  plus : Mark → Mark → Mark
  minus : Mark → Mark
  times : Mark → Mark → Mark
  mirror : Mark → Mark
  reciprocal : Mark → Mark

def arithmetic : Arithmetic := ⟨zero,unit,add,neg,mul,conj,inv⟩

/-- The diagonal feet must agree. This compares responses of the candidate
kernels directly. -/
def DiagonalSum (k : Kernels) (x y z : Mark) : Prop :=
  ∃ p, KernelFoot k (point diagonal) (join x y) p ∧ KernelFoot k (point diagonal) z.val p

theorem diagonalSum_iff (x y z : Mark) : DiagonalSum K x y z ↔ Sum x y z := by
  have hd : pointNorm (point diagonal)=1 := (overlap_pairing _ _).symm.trans (joint_diagonal true).1
  unfold DiagonalSum NativeAxisConstruction.Sum D
  simp only [kernelFoot_iff hd,foot_iff _ _ _ hd,foot_eq]
  constructor
  · rintro ⟨p,hp,hq⟩
    exact hp.symm.trans hq
  · intro h
    exact ⟨_,rfl,h⟩

/-- Compatibility is tested on every event of both signs. None of the
associativity, distributivity, anisotropy or cancellation laws is a clause. -/
structure Fits (I : Type) (k : Kernels) (A : Arithmetic) : Prop where
  base : ConstantRow k A.base.val
  calibration : A.one=unit
  sum : ∀ x y, DiagonalSum k x y (A.plus x y)
  reversal : ∀ x, (A.minus x).val=R (R x.val)
  product : ∀ x, ∃ F, (∀ face, Visible I face k F) ∧ F A.one.val=x.val ∧
      ∀ y, (A.times x y).val=F y.val
  reflection : ∀ x, Orth k (join (A.minus (A.mirror x)) A.one) (join A.one x)
  preimage : ∀ x, x≠A.base → A.times x (A.reciprocal x)=A.one
  atZero : A.reciprocal A.base=A.base

theorem neg_val (x : Mark) : (neg x).val=R (R x.val) := by
  rw [coords (neg x),read_neg,coords x,R_eq,R_eq]
  change (-read x,0)=(-read x,-0)
  apply Prod.ext <;> simp only <;> grind

theorem mul_val (x y : Mark) : (mul x y).val=operator x y.val := by
  rw [coords (mul x y),read_mul,operator_eq,coords y]
  change (read x*read y,0)=(read x*read y,read x*0)
  grind

theorem arithmetic_fits (I : Type) : Fits I K arithmetic where
  base := (zero_iff _).mpr rfl
  calibration := rfl
  sum := fun x y => (diagonalSum_iff _ _ _).mpr ((sum_iff _ _ _).mpr (read_add x y))
  reversal := neg_val
  product := by
    intro x
    have hf := (Classical.choose_spec (unique_operator x)).1
    exact ⟨operator x,fun face => (visible_iff I face K _).mpr hf.1,hf.2,mul_val x⟩
  reflection := fun x => (conjugate_iff _ _).mpr (read_conj x)
  preimage := mul_inv
  atZero := inv_zero

theorem fits_unique (A : Arithmetic) (h : Fits I K A) : A=arithmetic := by
  have hb : A.base=zero := Subtype.ext ((zero_iff _).mp h.base)
  have hu := h.calibration
  have ha : A.plus=add := by
    funext x y
    exact (Classical.choose_spec (unique_sum x y)).2 _ ((diagonalSum_iff _ _ _).mp (h.sum x y))
  have hn : A.minus=neg := funext fun x => Subtype.ext ((h.reversal x).trans (neg_val x).symm)
  have hm : A.times=mul := by
    funext x y
    obtain ⟨F,hF,h1,hp⟩ := h.product x
    rw [hu] at h1
    have he := (Classical.choose_spec (unique_operator x)).2 F
      ⟨(visible_iff I true K F).mp (hF true),h1⟩
    exact Subtype.ext ((hp y).trans ((congrFun he y.val).trans (mul_val x y).symm))
  have hc : A.mirror=conj := by
    funext x
    have hh := h.reflection x
    rw [hu,hn] at hh
    exact (Classical.choose_spec (unique_conjugate x)).2 _ hh
  have hi : A.reciprocal=inv := by
    funext x
    by_cases hz : x=zero
    · subst x
      have hh := h.atZero
      rw [hb] at hh
      exact hh.trans inv_zero.symm
    · have hh := h.preimage x (hb.symm ▸ hz)
      rw [hm,hu] at hh
      exact inverse_unique _ _ hz hh
  cases A
  simp only at hb hu ha hn hm hc hi
  subst_vars
  rfl

def reconstructed (A : Arithmetic) (face : Bool) (x y : Point) : Mark :=
  let t := A.plus (A.times (horizontal x) (A.mirror (horizontal y)))
    (A.times (vertical x) (A.mirror (vertical y)))
  let b := A.plus A.one (if face then t else A.minus t)
  let c := A.times (A.times b b) b
  if face then c else A.reciprocal c

theorem reads_kernel (face : Bool) (x y : Point) :
    read (reconstructed arithmetic face x y)=K face x y := by
  unfold K
  rw [NativeJointSigned.kernel_eq]
  cases face <;>
    simp only [reconstructed,arithmetic,if_true,Bool.false_eq_true,if_false,
      read_inv,read_add,read_mul,read_conj,read_neg,read_unit,horizontal_eq,vertical_eq,
      NativeSelection.profile,NativeCompletedPointGeometry.pairing]
  · apply congrArg NativeCauchyScalarInverse.inverse
    grind
  · grind

def JointSolution (I : Type) (p : Family I × Arithmetic) : Prop :=
  Specified I p.1 ∧ Fits I p.1.1 p.2

def Reproduces (p : Family I × Arithmetic) : Prop :=
  ∀ face x y, read (reconstructed p.2 face x y)=p.1.1 face x y

theorem joint_iff (p : Family I × Arithmetic) :
    JointSolution I p ↔ p=(selected I,arithmetic) := by
  constructor
  · rintro ⟨h,hA⟩
    have he := specified_eq_selected _ h
    rw [he] at hA
    exact Prod.ext he (fits_unique _ hA)
  · rintro rfl
    exact ⟨selected_specified I,arithmetic_fits I⟩

theorem reproduces (p : Family I × Arithmetic) (hp : JointSolution I p) : Reproduces p := by
  rw [(joint_iff p).mp hp]
  exact reads_kernel

/-- The arithmetic diagrams have exactly one solution over every specified
family. Adding them does not restrict the earlier family predicate. -/
theorem extension_iff (f : Family I) :
    Specified I f ↔ ∃ A, JointSolution I (f,A) ∧ ∀ B, JointSolution I (f,B) → B=A := by
  constructor
  · intro h
    rw [specified_eq_selected _ h]
    exact ⟨arithmetic,(joint_iff _).mpr rfl,
      fun B hB => congrArg Prod.snd ((joint_iff _).mp hB)⟩
  · rintro ⟨_,h,_⟩
    exact h.1

theorem unique_reproducing_solution (I : Type) :
    ∃ p : Family I × Arithmetic, (JointSolution I p ∧ Reproduces p) ∧
      ∀ q, JointSolution I q → q=p :=
  ⟨(selected I,arithmetic),⟨(joint_iff _).mpr rfl,reads_kernel⟩,fun q => (joint_iff q).mp⟩

end Concise.NativeGeometricFixedPoint
