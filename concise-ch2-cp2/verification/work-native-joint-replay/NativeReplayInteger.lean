import NativePolarSolution

/-! Read a signed numeral by unit steps and the incidence opposite.
Strict order on the resulting points means that a positive number of
unit steps separates them. Neither graph takes a scalar chart as data. -/
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Numeral ChartMap Plus Opposite Difference Times)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop}

def IntegerReading (Q : X → X → Prop) (e f : X) : Int → X → Prop
  | .ofNat n, z => Numeral Q e f n z
  | .negSucc n, z => ∃ x, Numeral Q e f (Nat.succ n) x ∧ Opposite Q e f x z

def PointLT (Q : X → X → Prop) (e f x y : X) : Prop :=
  ∃ n z, Numeral Q e f (Nat.succ n) z ∧ Plus Q e f x z y

def PointLE (Q : X → X → Prop) (e f x y : X) : Prop :=
  x=y ∨ PointLT Q e f x y

variable (C : ChartMap Q)

def intPoint (a : Int) := C.axisPoint (a : Scalar)

theorem integer_iff (a : Int) (x : X) : IntegerReading Q C.E C.F a x ↔ x=intPoint C a := by
  cases a with
  | ofNat n => exact C.numeral n x
  | negSucc n =>
    rw [IntegerReading,intPoint]
    simp only [C.numeral,exists_eq_left,C.opposite]
    exact iff_of_eq (congrArg (fun b => x=C.axisPoint b)
      (NativeCauchyScalars.intValue_neg (((n+1 : Nat) : Int))).symm)

theorem intPoint_eq (a b : Int) : intPoint C a=intPoint C b ↔ a=b := by
  rw [intPoint,intPoint,C.axis_eq]
  exact ⟨fun h => Rat.intCast_inj.mp
    (NativeGaussianRational.ofRat_injective (NativeCauchyScalars.embed_injective h)),
    fun h => congrArg (fun k : Int => (k : Scalar)) h⟩

theorem integer_unique (a : Int) :
    ∃ x, IntegerReading Q C.E C.F a x ∧ ∀ y, IntegerReading Q C.E C.F a y → y=x :=
  ⟨_,(integer_iff C a _).mpr rfl,fun y => (integer_iff C a y).mp⟩

theorem integer_injective {a b : Int} {x : X} (h : IntegerReading Q C.E C.F a x)
    (g : IntegerReading Q C.E C.F b x) : a=b :=
  (intPoint_eq C a b).mp (((integer_iff C a x).mp h).symm.trans ((integer_iff C b x).mp g))

theorem int_plus (a b : Int) (x : X) :
    Plus Q C.E C.F (intPoint C a) (intPoint C b) x ↔ x=intPoint C (a+b) := by
  rw [intPoint,intPoint,intPoint,C.plus]
  exact iff_of_eq (congrArg (fun t => x=C.axisPoint t)
    (Lean.Grind.Ring.intCast_add (α:=Scalar) a b).symm)

theorem int_times (a b : Int) (x : X) :
    Times Q C.E C.F (intPoint C a) (intPoint C b) x ↔ x=intPoint C (a*b) := by
  rw [intPoint,intPoint,intPoint,C.times]
  exact iff_of_eq (congrArg (fun t => x=C.axisPoint t)
    (Lean.Grind.Ring.intCast_mul (α:=Scalar) a b).symm)

theorem int_difference (a b : Int) (x : X) :
    Difference Q C.E C.F (intPoint C a) (intPoint C b) x ↔ x=intPoint C (a-b) := by
  rw [intPoint,intPoint,intPoint,C.difference]
  exact iff_of_eq (congrArg (fun t => x=C.axisPoint t)
    (Lean.Grind.Ring.intCast_sub (α:=Scalar) a b).symm)

theorem int_opposite (a : Int) (x : X) :
    Opposite Q C.E C.F (intPoint C a) x ↔ x=intPoint C (-a) := by
  rw [intPoint,intPoint,C.opposite]
  exact iff_of_eq (congrArg (fun t => x=C.axisPoint t)
    (Lean.Grind.Ring.intCast_neg (α:=Scalar) a).symm)

theorem point_lt_iff (a b : Int) :
    PointLT Q C.E C.F (intPoint C a) (intPoint C b) ↔ a<b := by
  constructor
  · rintro ⟨n,z,hz,h⟩
    have he := (integer_iff C (((n+1 : Nat) : Int)) z).mp hz
    rw [he,int_plus,intPoint_eq] at h
    omega
  · intro h
    let n := (b-a-1).toNat
    have he : b=a+((n+1 : Nat) : Int) := by unfold n; omega
    exact ⟨n,_,(C.numeral _ _).mpr rfl,(int_plus C a (((n+1 : Nat) : Int)) _).mpr
      ((intPoint_eq C _ _).mpr he)⟩

theorem point_le_iff (a b : Int) :
    PointLE Q C.E C.F (intPoint C a) (intPoint C b) ↔ a≤b := by
  rw [PointLE,intPoint_eq,point_lt_iff]
  omega

#print axioms IntegerReading
#print axioms PointLT
#print axioms PointLE
#print axioms integer_iff
#print axioms integer_injective
#print axioms int_plus
#print axioms int_times
#print axioms int_difference
#print axioms int_opposite
#print axioms point_lt_iff
#print axioms point_le_iff
end Concise.NativeIncidenceDiagram
