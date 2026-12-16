import NativeAxisConstruction

/-! The same geometric diagrams determine conjugation and the genuine inverse.
Even the distinguished zero is detectable by its constant kernel row.
The reciprocal at zero is a separate totalization convention. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeAxisConstruction
open NativeCompletedScalarAlgebra (Scalar star star_zero star_neg star_one star_involutive)
open NativeCompletedPointGeometry (Point origin pairing pointNorm)
open NativeKernelProjection
open NativeJointSigned (kernel_eq)

def ConstantRow (k : Kernels) (x : Point) := ∀ face y z, k face x y=k face x z

theorem zero_iff (x : Point) : ConstantRow K x ↔ x=zero.val := by
  constructor
  · intro h
    apply NativeCompletedDatumBridge.point_anisotropy
    apply (orth_iff x x).mp
    intro face
    rw [h face x origin]
    unfold K
    rw [kernel_eq,kernel_eq]
    have hz (p : Point) : pairing origin p=0 := by
      unfold pairing origin
      rw [star_zero]
      grind
    rw [hz,hz]
  · intro h face y z
    rw [h]
    unfold K
    rw [kernel_eq,kernel_eq]
    have hz (p : Point) : pairing p zero.val=0 := by
      change star p.1*0+star p.2*0=0
      grind
    rw [hz,hz]

/-- The two marked graph directions must be perpendicular. -/
def Conjugate (x y : Mark) := Orth K (join (neg y) unit) (join unit x)

theorem conjugate_iff (x y : Mark) : Conjugate x y ↔ read y=star (read x) := by
  rw [Conjugate,orth_iff,join_eq,join_eq,read_neg,read_unit]
  simp only [pairing,NativeCauchyScalars.star_one]
  change 1*(-read y)+star (read x)*1=0 ↔ _
  constructor <;> intro h <;> grind

theorem unique_conjugate (x : Mark) :
    ∃ y, Conjugate x y ∧ ∀ z, Conjugate x z → z=y :=
  ⟨mark (star (read x)),(conjugate_iff _ _).mpr rfl,
    fun _ h => read_injective ((conjugate_iff _ _).mp h)⟩

def conj (x : Mark) := Classical.choose (unique_conjugate x)
theorem read_conj (x : Mark) : read (conj x)=star (read x) :=
  (conjugate_iff _ _).mp (Classical.choose_spec (unique_conjugate x)).1

theorem nonzero {x : Mark} (hx : x ≠ zero) : read x ≠ 0 :=
  fun h => hx (read_injective (h.trans read_zero.symm))

theorem unique_preimage (x : Mark) (hx : x ≠ zero) :
    ∃ y, mul x y=unit ∧ ∀ z, mul x z=unit → z=y := by
  refine ⟨mark ((read x)⁻¹),read_injective ?_,fun z hz => read_injective ?_⟩
  · rw [read_mul,read_mark,read_unit]
    exact NativeCauchyScalarInverse.mul_inverse_cancel _ (nonzero hx)
  · have he := congrArg read hz
    rw [read_mul,read_unit] at he
    exact NativeCauchyScalarInverse.inverse_unique _ _ (nonzero hx) he

def inv (x : Mark) : Mark := by
  classical
  exact if h : x=zero then zero else Classical.choose (unique_preimage x h)

theorem inv_zero : inv zero=zero := by simp [inv]
theorem mul_inv (x : Mark) (hx : x ≠ zero) : mul x (inv x)=unit := by
  rw [inv,dif_neg hx]
  exact (Classical.choose_spec (unique_preimage x hx)).1

theorem read_inv (x : Mark) : read (inv x)=(read x)⁻¹ := by
  by_cases h : x=zero
  · rw [h,inv_zero,read_zero]
    exact NativeCauchyScalarInverse.inverse_zero.symm
  · have he := congrArg read (mul_inv x h)
    rw [read_mul,read_unit] at he
    exact NativeCauchyScalarInverse.inverse_unique _ _ (nonzero h) he

theorem inv_mul (x : Mark) (hx : x ≠ zero) : mul (inv x) x=unit := by
  apply read_injective
  rw [read_mul,read_inv,read_unit]
  exact NativeCauchyScalarInverse.inverse_mul_cancel _ (nonzero hx)

theorem inverse_unique (x y : Mark) (hx : x ≠ zero) (h : mul x y=unit) : y=inv x := by
  rw [inv,dif_neg hx]
  exact (Classical.choose_spec (unique_preimage x hx)).2 y h

theorem axis_anisotropy (x y : Mark) :
    add (mul (conj x) x) (mul (conj y) y)=zero ↔ x=zero ∧ y=zero := by
  constructor
  · intro h
    have he := congrArg read h
    rw [read_add,read_mul,read_mul,read_conj,read_conj,read_zero] at he
    have hs := NativeCauchyScalarPositive.anisotropy (read x) (read y) he
    exact ⟨read_injective hs.1,read_injective hs.2⟩
  · rintro ⟨rfl,rfl⟩
    apply read_injective
    rw [read_add,read_mul,read_conj,read_zero]
    grind

def pointSum (p q : Point) := join (add (horizontal p) (horizontal q)) (add (vertical p) (vertical q))
def pointOpposite (p : Point) := R (R p)

theorem pointSum_eq (p q : Point) : pointSum p q=NativeCompletedPointGeometry.pointAdd p q := by
  rw [pointSum,join_eq,read_add,read_add,horizontal_eq,horizontal_eq,vertical_eq,vertical_eq]
  rfl

theorem opposite_eq (p : Point) : pointOpposite p=NativeCompletedPointGeometry.pointNeg p := by
  rw [pointOpposite,R_eq,R_eq]
  rfl

/-- A point group assembled from the projections and returns. -/
def group : NativeJointOperatorScalarsCore.PointGroup Point where
  zero := zero.val
  add := pointSum
  neg := pointOpposite
  add_assoc := by
    intro a b c
    simp only [pointSum_eq]
    exact NativeCompletedPointGeometry.pointGroup.add_assoc _ _ _
  add_comm := by
    intro a b
    rw [pointSum_eq,pointSum_eq]
    exact NativeCompletedPointGeometry.pointGroup.add_comm _ _
  zero_add := by
    intro a
    rw [pointSum_eq]
    exact NativeCompletedPointGeometry.pointGroup.zero_add _
  neg_add := by
    intro a
    rw [pointSum_eq,opposite_eq]
    exact NativeCompletedPointGeometry.pointGroup.neg_add _

theorem group_eq : group=NativeCompletedPointGeometry.pointGroup := by
  have ha : pointSum=NativeCompletedPointGeometry.pointAdd := funext fun p => funext (pointSum_eq p)
  have hn : pointOpposite=NativeCompletedPointGeometry.pointNeg := funext opposite_eq
  unfold group NativeCompletedPointGeometry.pointGroup
  simp only [ha,hn]
  rfl

end Concise.NativeAxisConstruction
