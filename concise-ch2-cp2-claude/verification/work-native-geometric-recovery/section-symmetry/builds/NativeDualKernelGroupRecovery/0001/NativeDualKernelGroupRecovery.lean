import NativeDualKernelSymmetries

/-! Finite equations for addition, anisotropy and the fixed point of the
companion. All observations here use the same four paired probes. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeDualKernelCoordinates
open NativeCompletedPointGeometry (Scalar)
open NativeCauchyScalars (star)

/-- The unnormalized linear coefficient obtained by cancelling the two cubic terms. -/
def linearPart (s : Signature) (axis : Bool) : Scalar :=
  8*difference s.val axis false - difference s.val axis true

theorem linearPart_eq (s : Signature) (axis : Bool) :
    linearPart s axis = 9 * NativeKernelCenterRecovery.coordinate axis (point s) := by
  have h : NativeKernelCenterRecovery.coordinate axis (point s) =
      linearPart s axis * (9 : Scalar)⁻¹ := by cases axis <;> rfl
  have nine : (9 : Scalar) * (9 : Scalar)⁻¹ = 1 :=
    NativeCauchyScalarInverse.mul_inverse_cancel _ (NativeCauchyScalars.cast_nat_ne_zero (n := 9) (by decide))
  rw [h]
  grind

theorem linearPart_injective (s t : Signature)
    (h : ∀ axis, linearPart s axis = linearPart t axis) : s=t := by
  apply point_injective
  apply Prod.ext
  · exact congrArg (fun x : Scalar => x*(9 : Scalar)⁻¹) (h false)
  · exact congrArg (fun x : Scalar => x*(9 : Scalar)⁻¹) (h true)

theorem linearPart_zero (axis : Bool) : linearPart zero axis = 0 := by
  rw [linearPart_eq,point_zero]
  cases axis <;> change (9 : Scalar)*0 = 0 <;> grind

theorem linearPart_add (s t : Signature) (axis : Bool) :
    linearPart (add s t) axis = linearPart s axis + linearPart t axis := by
  rw [linearPart_eq,point_add,linearPart_eq,linearPart_eq]
  cases axis <;> simp only [NativeKernelCenterRecovery.coordinate,NativeCompletedPointGeometry.pointAdd,
    Bool.false_eq_true,if_false,if_true] <;> grind

/-- Measure the output directly against the inputs without referencing a point label. -/
def SumRelation (s t u : Signature) : Prop :=
  ∀ axis, linearPart u axis = linearPart s axis + linearPart t axis

theorem sum_iff (s t u : Signature) : SumRelation s t u ↔ u = add s t := by
  constructor
  · intro h
    exact linearPart_injective u _ (fun i => (h i).trans (linearPart_add s t i).symm)
  · intro h
    rw [h]
    exact linearPart_add s t

theorem unique_sum (s t : Signature) :
    ∃ u, SumRelation s t u ∧ ∀ v, SumRelation s t v → v = u :=
  ⟨add s t,linearPart_add s t,fun v => (sum_iff s t v).mp⟩

/-- Any group whose addition adds these two measured coefficients coincides
with the group constructed from signatures. -/
theorem group_unique (G : NativeJointOperatorScalarsCore.PointGroup Signature)
    (h : ∀ s t, SumRelation s t (G.add s t)) : G = pointGroup := by
  have hAdd : G.add = pointGroup.add := funext fun s => funext fun t => (sum_iff s t _).mp (h s t)
  have hZero : G.zero = pointGroup.zero := by
    have hh := G.zero_add pointGroup.zero
    rw [hAdd,pointGroup.add_zero] at hh
    exact hh
  have hNeg : G.neg = pointGroup.neg := by
    funext s
    apply pointGroup.add_right_cancel (a := s)
    have hh := G.neg_add s
    rw [hAdd,hZero] at hh
    exact hh.trans (pointGroup.neg_add s).symm
  cases G
  unfold pointGroup at *
  simp only at hAdd hZero hNeg
  subst_vars
  rfl

def energy (s : Signature) : Scalar :=
  star (linearPart s false) * linearPart s false +
  star (linearPart s true) * linearPart s true

theorem anisotropy (s : Signature) : energy s = 0 ↔ s = zero := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := NativeCauchyScalarPositive.anisotropy (linearPart s false) (linearPart s true) h
    apply linearPart_injective
    intro i
    rw [linearPart_zero]
    cases i
    · exact h₁
    · exact h₂
  · intro h
    rw [h,energy,linearPart_zero,linearPart_zero]
    grind

theorem companion_fixed_iff (s : Signature) : turnPairs s.val = s.val ↔ s = zero := by
  constructor
  · intro h
    have hs : turn s = s := Subtype.ext ((turn_values s).trans h)
    apply point_injective
    rw [point_zero]
    exact NativeCompletedDatumBridge.quarterTurn_fixed_point_free _
      ((point_turn s).symm.trans (congrArg point hs))
  · intro h
    rw [h,← turn_values]
    exact congrArg Subtype.val (pointGroup.additive_zero quarterTurn.additive)

end Concise.NativeDualKernelCoordinates
