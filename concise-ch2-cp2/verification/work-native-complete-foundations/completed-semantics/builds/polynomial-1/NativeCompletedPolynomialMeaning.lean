import NativeCompletedScalarAlgebra
import Concise.NativeGeometryCore

/-! Polynomial normalization over the explicitly constructed Cauchy quotient ring.
The ring and star laws are proved in NativeCauchyScalars; none are parameters.
An arbitrary inverse is retained only in this inverse-free helper fragment. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedPolynomialMeaning
open NativeGeometryCore NativeCompletedScalarAlgebra
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
universe u

abbrev Carrier := NativeCauchyScalars.CompletedScalar

def evalAtom (ρ : Nat → Carrier) (a : Atom) : Carrier :=
  if a.starred then star (ρ a.index) else ρ a.index

def evalMonomial (ρ : Nat → Carrier) : Monomial → Carrier
  | [] => 1
  | a :: m => evalAtom ρ a * evalMonomial ρ m

def evalPolynomial (ρ : Nat → Carrier) : Polynomial → Carrier
  | [] => 0
  | (m,c) :: p => (c : Carrier) * evalMonomial ρ m + evalPolynomial ρ p

theorem evalAtom_star (ρ : Nat → Carrier) (a : Atom) :
    evalAtom ρ a.star = star (evalAtom ρ a) := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [Atom.star,evalAtom,star_involutive]

theorem eval_insertAtom (ρ : Nat → Carrier) (a : Atom) (m : Monomial) :
    evalMonomial ρ (insertAtom a m) = evalAtom ρ a * evalMonomial ρ m := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    simp only [insertAtom]
    split
    · rfl
    · simp only [evalMonomial,ih]; grind

theorem eval_monomialMul (ρ : Nat → Carrier) (m n : Monomial) :
    evalMonomial ρ (monomialMul m n) = evalMonomial ρ m * evalMonomial ρ n := by
  induction m with
  | nil => simp [monomialMul,evalMonomial,one_mul]
  | cons a m ih => simp only [monomialMul,eval_insertAtom,ih,evalMonomial]; grind

theorem eval_monomialConj (ρ : Nat → Carrier) (m : Monomial) :
    evalMonomial ρ (monomialConj m) = star (evalMonomial ρ m) := by
  induction m with
  | nil => exact (star_one).symm
  | cons a m ih => simp only [monomialConj,eval_insertAtom,evalAtom_star,ih,evalMonomial,star_mul]

theorem eval_insertCoeff (ρ : Nat → Carrier) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial ρ (insertCoeff m c p) =
      (c : Carrier) * evalMonomial ρ m + evalPolynomial ρ p := by
  induction p with
  | nil => by_cases hc : c = 0 <;> simp [insertCoeff,hc,evalPolynomial,intCast_zero,zero_mul,add_zero]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    by_cases hc : c = 0
    · simp [insertCoeff,hc,evalPolynomial,intCast_zero,zero_mul,Lean.Grind.AddCommMonoid.zero_add]
    · by_cases hm : m = n
      · subst n
        by_cases hz : c + d = 0
        · have hzC : (c : Carrier) + (d : Carrier) = 0 := by
            rw [← intCast_add, hz, intCast_zero]
          simp only [insertCoeff,hc,if_false,hz,if_pos,evalPolynomial]
          grind
        · simp only [insertCoeff,hc,if_false,if_pos,hz,evalPolynomial,intCast_add]; grind
      · simp only [insertCoeff,hc,if_false,hm]
        split
        · simp only [evalPolynomial]
        · simp only [evalPolynomial,ih]; grind

theorem eval_polyAdd (ρ : Nat → Carrier) (p q : Polynomial) :
    evalPolynomial ρ (polyAdd p q) = evalPolynomial ρ p + evalPolynomial ρ q := by
  induction p with
  | nil => simp [polyAdd,evalPolynomial,Lean.Grind.AddCommMonoid.zero_add]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyAdd,eval_insertCoeff,ih,evalPolynomial]; grind

theorem eval_polyNeg (ρ : Nat → Carrier) (p : Polynomial) :
    evalPolynomial ρ (polyNeg p) = -evalPolynomial ρ p := by
  induction p with
  | nil => exact (neg_zero (M := Carrier)).symm
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyNeg,evalPolynomial,ih,intCast_neg]; grind

theorem eval_polyScale (ρ : Nat → Carrier) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial ρ (polyScale m c p) =
      (c : Carrier) * evalMonomial ρ m * evalPolynomial ρ p := by
  induction p with
  | nil => simp [polyScale,evalPolynomial,mul_zero]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    simp only [polyScale,eval_insertCoeff,eval_monomialMul,ih,evalPolynomial,intCast_mul]
    grind

theorem eval_polyMul (ρ : Nat → Carrier) (p q : Polynomial) :
    evalPolynomial ρ (polyMul p q) = evalPolynomial ρ p * evalPolynomial ρ q := by
  induction p with
  | nil => simp [polyMul,evalPolynomial,zero_mul]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyMul,eval_polyAdd,eval_polyScale,ih,evalPolynomial]; grind

theorem eval_polyConj (ρ : Nat → Carrier) (p : Polynomial) :
    evalPolynomial ρ (polyConj p) = star (evalPolynomial ρ p) := by
  induction p with
  | nil => exact (star_zero).symm
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyConj,eval_insertCoeff,eval_monomialConj,ih,evalPolynomial,star_add,star_mul]
    rw [show star (c : Carrier) = c from star_int c]


/-- Syntax restriction; no assertion of a missing inverse law. -/
def InverseFree : Term → Prop
  | .var _ | .zero | .one => True
  | .neg a | .conj a => InverseFree a
  | .add a b | .mul a b => InverseFree a ∧ InverseFree b
  | .inv _ => False

def evalTerm (inverse : Carrier → Carrier) (ρ : Nat → Carrier) : Term → Carrier
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .neg a => -evalTerm inverse ρ a
  | .add a b => evalTerm inverse ρ a + evalTerm inverse ρ b
  | .mul a b => evalTerm inverse ρ a * evalTerm inverse ρ b
  | .inv a => inverse (evalTerm inverse ρ a)
  | .conj a => star (evalTerm inverse ρ a)

theorem eval_polyOne (ρ : Nat → Carrier) : evalPolynomial ρ polyOne = 1 := by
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

theorem normalize_num (inverse : Carrier → Carrier) (ρ : Nat → Carrier)
    (t : Term) (h : InverseFree t) :
    evalPolynomial ρ (normalize t).num = evalTerm inverse ρ t := by
  induction t with
  | var i => simp [normalize,polyAtom,evalTerm,evalPolynomial,evalMonomial,evalAtom,intCast_one,mul_one,one_mul,add_zero]
  | zero => rfl
  | one => exact eval_polyOne ρ
  | neg a ih => exact (eval_polyNeg ρ _).trans (congrArg Neg.neg (ih h))
  | add a b iha ihb =>
    change evalPolynomial ρ (rationalAdd (normalize a) (normalize b)).num = _
    unfold rationalAdd
    rw [normalize_den a h.1, normalize_den b h.2]
    simp only [ite_true,eval_polyAdd,iha h.1,ihb h.2,evalTerm]
  | mul a b iha ihb =>
    change evalPolynomial ρ (polyMul (normalize a).num (normalize b).num) = _
    rw [eval_polyMul,iha h.1,ihb h.2]
    rfl
  | inv a ih => exact False.elim h
  | conj a ih => exact (eval_polyConj ρ _).trans (congrArg (star) (ih h))

/-- The actual unchanged rational checker is sound on its inverse-free fragment
in the constructed operator ring. No nonzero/field condition is used. -/
theorem checkEq_sound (inverse : Carrier → Carrier) (ρ : Nat → Carrier)
    (guards : Context) (a b : Term) (ha : InverseFree a) (hb : InverseFree b)
    (h : checkEq guards a b = true) : evalTerm inverse ρ a = evalTerm inverse ρ b := by
  simp only [checkEq,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc := congrArg (evalPolynomial ρ) h.2
  rw [eval_polyMul,eval_polyMul,normalize_den a ha,normalize_den b hb,eval_polyOne,
    mul_one,mul_one,normalize_num inverse ρ a ha,normalize_num inverse ρ b hb] at hc
  exact hc

end Concise.NativeCompletedPolynomialMeaning
