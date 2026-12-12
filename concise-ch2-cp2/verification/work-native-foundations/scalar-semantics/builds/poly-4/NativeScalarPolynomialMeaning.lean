import NativeScalarOperatorRing
import Concise.NativeGeometryCore

/-! Soundness of the existing polynomial checker over the constructed operator
ring. Only inverse-free normalization is asserted; an arbitrary total function
interprets inverse syntax outside this fragment, with no field law assumed. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeScalarPolynomialMeaning
open NativeGeometryCore NativeScalarOperatorRing
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)

abbrev Carrier := Scalar G J

def evalAtom (ρ : Nat → Carrier G J) (a : Atom) : Carrier G J :=
  if a.starred then star G J K (ρ a.index) else ρ a.index

def evalMonomial (ρ : Nat → Carrier G J) : Monomial → Carrier G J
  | [] => 1
  | a :: m => evalAtom G J K ρ a * evalMonomial ρ m

def evalPolynomial (ρ : Nat → Carrier G J) : Polynomial → Carrier G J
  | [] => 0
  | (m,c) :: p => (c : Carrier G J) * evalMonomial G J K ρ m + evalPolynomial ρ p

theorem evalAtom_star (ρ : Nat → Carrier G J) (a : Atom) :
    evalAtom G J K ρ a.star = star G J K (evalAtom G J K ρ a) := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [Atom.star,evalAtom,star_involutive]

theorem eval_insertAtom (ρ : Nat → Carrier G J) (a : Atom) (m : Monomial) :
    evalMonomial G J K ρ (insertAtom a m) = evalAtom G J K ρ a * evalMonomial G J K ρ m := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    simp only [insertAtom]
    split
    · rfl
    · simp only [evalMonomial,ih]; grind

theorem eval_monomialMul (ρ : Nat → Carrier G J) (m n : Monomial) :
    evalMonomial G J K ρ (monomialMul m n) = evalMonomial G J K ρ m * evalMonomial G J K ρ n := by
  induction m with
  | nil => simp [monomialMul,evalMonomial,one_mul]
  | cons a m ih => simp only [monomialMul,eval_insertAtom,ih,evalMonomial]; grind

theorem eval_monomialConj (ρ : Nat → Carrier G J) (m : Monomial) :
    evalMonomial G J K ρ (monomialConj m) = star G J K (evalMonomial G J K ρ m) := by
  induction m with
  | nil => exact (star_one G J K).symm
  | cons a m ih => simp only [monomialConj,eval_insertAtom,evalAtom_star,ih,evalMonomial,star_mul]

theorem eval_insertCoeff (ρ : Nat → Carrier G J) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial G J K ρ (insertCoeff m c p) =
      (c : Carrier G J) * evalMonomial G J K ρ m + evalPolynomial G J K ρ p := by
  induction p with
  | nil => by_cases hc : c = 0 <;> simp [insertCoeff,hc,evalPolynomial,intCast_zero,zero_mul,add_zero]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    by_cases hc : c = 0
    · simp [insertCoeff,hc,evalPolynomial,intCast_zero,zero_mul,Lean.Grind.AddCommMonoid.zero_add]
    · by_cases hm : m = n
      · subst n
        by_cases hz : c + d = 0
        · have hzC : (c : Carrier G J) + (d : Carrier G J) = 0 := by
            rw [← intCast_add, hz, intCast_zero]
          simp only [insertCoeff,hc,if_false,hz,if_pos,evalPolynomial]
          grind
        · simp only [insertCoeff,hc,if_false,if_pos,hz,evalPolynomial,intCast_add]; grind
      · simp only [insertCoeff,hc,if_false,hm]
        split
        · simp only [evalPolynomial]
        · simp only [evalPolynomial,ih]; grind

theorem eval_polyAdd (ρ : Nat → Carrier G J) (p q : Polynomial) :
    evalPolynomial G J K ρ (polyAdd p q) = evalPolynomial G J K ρ p + evalPolynomial G J K ρ q := by
  induction p with
  | nil => simp [polyAdd,evalPolynomial,Lean.Grind.AddCommMonoid.zero_add]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyAdd,eval_insertCoeff,ih,evalPolynomial]; grind

theorem eval_polyNeg (ρ : Nat → Carrier G J) (p : Polynomial) :
    evalPolynomial G J K ρ (polyNeg p) = -evalPolynomial G J K ρ p := by
  induction p with
  | nil => exact (neg_zero (M := Carrier G J)).symm
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyNeg,evalPolynomial,ih,intCast_neg]; grind

theorem eval_polyScale (ρ : Nat → Carrier G J) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial G J K ρ (polyScale m c p) =
      (c : Carrier G J) * evalMonomial G J K ρ m * evalPolynomial G J K ρ p := by
  induction p with
  | nil => simp [polyScale,evalPolynomial,mul_zero]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    simp only [polyScale,eval_insertCoeff,eval_monomialMul,ih,evalPolynomial,intCast_mul]
    grind

theorem eval_polyMul (ρ : Nat → Carrier G J) (p q : Polynomial) :
    evalPolynomial G J K ρ (polyMul p q) = evalPolynomial G J K ρ p * evalPolynomial G J K ρ q := by
  induction p with
  | nil => simp [polyMul,evalPolynomial,zero_mul]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyMul,eval_polyAdd,eval_polyScale,ih,evalPolynomial]; grind

theorem eval_polyConj (ρ : Nat → Carrier G J) (p : Polynomial) :
    evalPolynomial G J K ρ (polyConj p) = star G J K (evalPolynomial G J K ρ p) := by
  induction p with
  | nil => exact (star_zero G J K).symm
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyConj,eval_insertCoeff,eval_monomialConj,ih,evalPolynomial,star_add,star_mul]
    rw [show star G J K (c : Carrier G J) = c from star_int G J K c]


/-- Syntax restriction; no assertion of a missing inverse law. -/
def InverseFree : Term → Prop
  | .var _ | .zero | .one => True
  | .neg a | .conj a => InverseFree a
  | .add a b | .mul a b => InverseFree a ∧ InverseFree b
  | .inv _ => False

def evalTerm (inverse : Carrier G J → Carrier G J) (ρ : Nat → Carrier G J) : Term → Carrier G J
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .neg a => -evalTerm inverse ρ a
  | .add a b => evalTerm inverse ρ a + evalTerm inverse ρ b
  | .mul a b => evalTerm inverse ρ a * evalTerm inverse ρ b
  | .inv a => inverse (evalTerm inverse ρ a)
  | .conj a => star G J K (evalTerm inverse ρ a)

theorem eval_polyOne (ρ : Nat → Carrier G J) : evalPolynomial G J K ρ polyOne = 1 := by
  simp only [polyOne,evalPolynomial,evalMonomial,intCast_one,mul_one,add_zero]

theorem normalize_den (t : Term) (h : InverseFree t) : (normalize t).den = polyOne := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | neg a ih => exact ih h
  | add a b iha ihb =>
    change (rationalAdd (normalize a) (normalize b)).den = polyOne
    unfold rationalAdd
    rw [iha h.1, ihb h.2]
    rfl
  | mul a b iha ihb =>
    change polyMul (normalize a).den (normalize b).den = polyOne
    rw [iha h.1, ihb h.2]
    rfl
  | inv a ih => exact False.elim h
  | conj a ih =>
    change polyConj (normalize a).den = polyOne
    rw [ih h]
    rfl

theorem normalize_num (inverse : Carrier G J → Carrier G J) (ρ : Nat → Carrier G J)
    (t : Term) (h : InverseFree t) :
    evalPolynomial G J K ρ (normalize t).num = evalTerm G J K inverse ρ t := by
  induction t with
  | var i => simp only [normalize,polyAtom,evalTerm,evalPolynomial,evalMonomial,evalAtom,if_false,intCast_one,mul_one,one_mul,add_zero]
  | zero => rfl
  | one => exact eval_polyOne G J K ρ
  | neg a ih => exact (eval_polyNeg G J K ρ _).trans (congrArg Neg.neg (ih h))
  | add a b iha ihb =>
    change evalPolynomial G J K ρ (rationalAdd (normalize a) (normalize b)).num = _
    unfold rationalAdd
    rw [normalize_den a h.1, normalize_den b h.2]
    simp only [if_pos rfl,eval_polyAdd,iha h.1,ihb h.2,evalTerm]
  | mul a b iha ihb =>
    change evalPolynomial G J K ρ (polyMul (normalize a).num (normalize b).num) = _
    rw [eval_polyMul,iha h.1,ihb h.2]
    rfl
  | inv a ih => exact False.elim h
  | conj a ih => exact (eval_polyConj G J K ρ _).trans (congrArg (star G J K) (ih h))

/-- The actual unchanged rational checker is sound on its inverse-free fragment
in the constructed operator ring. No nonzero/field condition is used. -/
theorem checkEq_sound (inverse : Carrier G J → Carrier G J) (ρ : Nat → Carrier G J)
    (guards : Context) (a b : Term) (ha : InverseFree a) (hb : InverseFree b)
    (h : checkEq guards a b = true) : evalTerm G J K inverse ρ a = evalTerm G J K inverse ρ b := by
  simp only [checkEq,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc := congrArg (evalPolynomial G J K ρ) h.2
  rw [eval_polyMul,eval_polyMul,normalize_den a ha,normalize_den b hb,eval_polyOne,
    mul_one,mul_one,normalize_num G J K inverse ρ a ha,normalize_num G J K inverse ρ b hb] at hc
  exact hc

end Concise.NativeScalarPolynomialMeaning
