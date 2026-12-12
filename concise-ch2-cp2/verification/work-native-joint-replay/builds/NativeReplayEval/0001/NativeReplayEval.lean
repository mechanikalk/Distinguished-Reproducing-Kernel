import NativeReplayIntegerTerms

/-! Compare fractions by drawing the two cross products on the same axis.
The integer fields provide only literal tokens. Denominators, signs,
products, sums and strict comparisons are read in the plane. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap)
variable {X : Type}

namespace PointCode

abbrev den (c : GaussianCode) : IntegerTerm := IntegerTerm.denominator c

variable (Q : X → X → Prop) (e f : X)

def Test (z : GaussianCode) (r s n : IntegerTerm) :=
  IntegerTerm.Equal Q e f (.mul (.lit z.re) n) (.mul r (den z)) ∧
  IntegerTerm.Equal Q e f (.mul (.lit z.im) n) (.mul s (den z))

def Same (x z : GaussianCode) := Test Q e f x (.lit z.re) (.lit z.im) (den z)
def Zero (z : GaussianCode) := Test Q e f z (.nat 0) (.nat 0) .one
def One (z : GaussianCode) := Test Q e f z .one (.nat 0) .one
def Imag (z : GaussianCode) := Test Q e f z (.nat 0) .one .one

def Neg (x z : GaussianCode) :=
  Test Q e f z (.neg (.lit x.re)) (.neg (.lit x.im)) (den x)

def Add (x y z : GaussianCode) :=
  Test Q e f z
    (.add (.mul (.lit x.re) (den y)) (.mul (.lit y.re) (den x)))
    (.add (.mul (.lit x.im) (den y)) (.mul (.lit y.im) (den x)))
    (.mul (den x) (den y))

def Mul (x y z : GaussianCode) :=
  Test Q e f z
    (.sub (.mul (.lit x.re) (.lit y.re)) (.mul (.lit x.im) (.lit y.im)))
    (.add (.mul (.lit x.re) (.lit y.im)) (.mul (.lit x.im) (.lit y.re)))
    (.mul (den x) (den y))

def Inv (x z : GaussianCode) := ¬ Zero Q e f x ∧ Mul Q e f x z ⟨1,0,0⟩

end PointCode

def PointPositive (Q : X → X → Prop) (e f : X) (c : GaussianCode) :=
  IntegerTerm.Less Q e f (.nat 0) (.lit c.re) ∧
    IntegerTerm.Equal Q e f (.lit c.im) (.nat 0)

def PointEval (Q : X → X → Prop) (e f : X) : GaussianTerm → GaussianCode → Prop
  | .zero, z => PointCode.Zero Q e f z
  | .one, z => PointCode.One Q e f z
  | .imag, z => PointCode.Imag Q e f z
  | .neg u, z => ∃ x, PointEval Q e f u x ∧ PointCode.Neg Q e f x z
  | .add u v, z => ∃ x y, PointEval Q e f u x ∧ PointEval Q e f v y ∧ PointCode.Add Q e f x y z
  | .mul u v, z => ∃ x y, PointEval Q e f u x ∧ PointEval Q e f v y ∧ PointCode.Mul Q e f x y z
  | .inv u, z => ∃ x, PointEval Q e f u x ∧ PointCode.Inv Q e f x z

variable {Q : X → X → Prop} (C : ChartMap Q)

namespace PointCode

theorem test_iff (z : GaussianCode) (r s n : IntegerTerm) :
    Test Q C.E C.F z r s n ↔ z.Test r.value s.value n.value := by
  rw [Test,IntegerTerm.equal_iff,IntegerTerm.equal_iff]
  exact Iff.rfl

theorem same_iff (x z : GaussianCode) : Same Q C.E C.F x z ↔ x.Same z :=
  test_iff C x (.lit z.re) (.lit z.im) (den z)

theorem zero_iff (z : GaussianCode) : Zero Q C.E C.F z ↔ z.Zero :=
  test_iff C z (.nat 0) (.nat 0) .one

theorem one_iff (z : GaussianCode) : One Q C.E C.F z ↔ z.One :=
  test_iff C z .one (.nat 0) .one

theorem imag_iff (z : GaussianCode) : Imag Q C.E C.F z ↔ z.Imag :=
  test_iff C z (.nat 0) .one .one

theorem neg_iff (x z : GaussianCode) : Neg Q C.E C.F x z ↔ x.Neg z :=
  test_iff C z (.neg (.lit x.re)) (.neg (.lit x.im)) (den x)

theorem add_iff (x y z : GaussianCode) : Add Q C.E C.F x y z ↔ x.Add y z := by
  rw [Add,test_iff]
  exact Iff.rfl

theorem mul_iff (x y z : GaussianCode) : Mul Q C.E C.F x y z ↔ x.Mul y z := by
  rw [Mul,test_iff]
  exact Iff.rfl

theorem inv_iff (x z : GaussianCode) : Inv Q C.E C.F x z ↔ x.Inv z :=
  and_congr (not_congr (zero_iff C x)) (mul_iff C x z ⟨1,0,0⟩)

end PointCode

theorem point_positive_iff (c : GaussianCode) : PointPositive Q C.E C.F c ↔ c.Positive := by
  rw [PointPositive,IntegerTerm.less_iff,IntegerTerm.equal_iff]
  exact Iff.rfl

theorem point_eval_iff (t : GaussianTerm) (c : GaussianCode) :
    PointEval Q C.E C.F t c ↔ GaussianCode.Eval t c := by
  induction t generalizing c with
  | zero => exact PointCode.zero_iff C c
  | one => exact PointCode.one_iff C c
  | imag => exact PointCode.imag_iff C c
  | neg u ih => exact exists_congr fun x => and_congr (ih x) (PointCode.neg_iff C x c)
  | add u v ih jh =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (ih x) (and_congr (jh y) (PointCode.add_iff C x y c))
  | mul u v ih jh =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (ih x) (and_congr (jh y) (PointCode.mul_iff C x y c))
  | inv u ih => exact exists_congr fun x => and_congr (ih x) (PointCode.inv_iff C x c)

/-- Changing to an equivalent unreduced code preserves every term test. -/
theorem point_eval_same {c d : GaussianCode} (h : PointCode.Same Q C.E C.F c d)
    (t : GaussianTerm) : PointEval Q C.E C.F t c ↔ PointEval Q C.E C.F t d :=
  (point_eval_iff C t c).trans ((GaussianCode.eval_same t ((PointCode.same_iff C c d).mp h)).trans
    (point_eval_iff C t d).symm)

#print axioms PointCode.Test
#print axioms PointPositive
#print axioms PointEval
#print axioms point_positive_iff
#print axioms point_eval_iff
#print axioms point_eval_same
end Concise.NativeIncidenceDiagram
