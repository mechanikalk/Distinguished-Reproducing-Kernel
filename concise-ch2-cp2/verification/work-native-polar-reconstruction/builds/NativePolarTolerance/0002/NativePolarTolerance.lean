import NativePolarCodes
import NativePolarRadius

/-! Tolerances and distances as point diagrams with finite integer
certificates. The relation is defined before the numerical comparison. -/
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Difference Plus)
variable {X : Type}

def GaussianCode.Positive (q : GaussianCode) := 0<q.re ∧ q.im=0

def Encoded (Q : X → X → Prop) (e f i : X) (q : GaussianCode) (x : X) :=
  ∃ t, GaussianCode.Eval t q ∧ GaussianTerm.Draw Q e f i t x

def Within (Q : X → X → Prop) (e f i x y : X) (q : GaussianCode) :=
  ∃ d a w b r, Difference Q e f x y d ∧ NormGraph Q e f d a ∧
    NormGraph Q e f w b ∧ Plus Q e f a b r ∧ Encoded Q e f i q r

def Tends (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  ∀ q : GaussianCode, q.Positive → ∃ N, ∀ n, N≤n → u n=x ∨ Within Q e f i (u n) x q

theorem GaussianCode.positive_iff (q : GaussianCode) :
    q.Positive ↔ ∃ ε : Rat, 0<ε ∧ q.value=NativeGaussianRational.ofRat ε := by
  have hd := q.pos_D
  rw [GaussianCode.cast_D] at hd
  have hi : (0 : Int)<q.re ↔ (0 : Rat)<(q.re : Rat) := by
    simpa only [Rat.intCast_zero] using (Rat.intCast_lt_intCast (a:=0) (b:=q.re)).symm
  constructor
  · rintro ⟨h,g⟩
    refine ⟨(q.re : Rat)/((q.den : Rat)+1),Rat.mul_pos (hi.mp h) (Rat.inv_pos.mpr hd),?_⟩
    apply NativeGaussianRational.Scalar.ext
    · rfl
    · change (q.im : Rat)/((q.den : Rat)+1)=0
      rw [g]
      grind
  · rintro ⟨ε,hε,he⟩
    have hr : (q.re : Rat)/((q.den : Rat)+1)=ε := congrArg NativeGaussianRational.Scalar.re he
    have hm : (q.im : Rat)/((q.den : Rat)+1)=0 := congrArg NativeGaussianRational.Scalar.im he
    constructor
    · apply hi.mpr
      rw [show (q.re : Rat)=ε*((q.den : Rat)+1) by grind]
      exact Rat.mul_pos hε hd
    · have heq : (q.im : Rat)=0 := by grind
      exact Rat.intCast_inj.mp heq

#print axioms Encoded
#print axioms Tends
end Concise.NativeIncidenceDiagram
