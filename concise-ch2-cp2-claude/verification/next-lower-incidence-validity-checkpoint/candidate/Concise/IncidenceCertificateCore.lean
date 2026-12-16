import Init
import Concise.PolynomialSemanticsCore
import Concise.CubicCheckerCore
import Concise.ProductCertificateCore

/-!
Finite coefficient certificates for the actual calibrated incidence
addition and multiplication recipes. Polynomial coefficients use lists of
exponent pairs; signed polynomials are positive/negative pairs. The checker
sees only closed Nat additions and equality/conjunction. No field, complex
number, geometric coordinate theorem, or assumed acceptance is used here.

The typed recipe syntax below mirrors ProjectiveArithmetic literally; a
separate IncidenceCoordinates bridge identifies it with the actual geometric AST and interprets
signed pairs in the complex carrier. Nat and Lean's kernel remain foundations.
-/
namespace Concise.IncidenceCertificateCore
open CompactCubicCore
open CubicCheckerCore (countTerm member member_sound member_complete multiplicity_zero_of_not_mem)

-- The coefficient checker is the existing proved closed-arithmetic checker.
def formulas (p q : Polynomial) : Polynomial → CubicCheckerCore.Formula
  | [] => .equal (.lit 0) (.lit 0)
  | n :: ns => .conj (.equal (countTerm n p) (countTerm n q)) (formulas p q ns)

def certificates (p q : Polynomial) : Polynomial → CubicCheckerCore.Proof
  | [] => .refl (.lit 0)
  | n :: ns => .conj (.closed (countTerm n p) (countTerm n q)) (certificates p q ns)

/-- Checking p++q covers every variable that occurs in either product. -/
def formulaFor (p q : Polynomial) : CubicCheckerCore.Formula := formulas p q (p ++ q)
def certificateFor (p q : Polynomial) : CubicCheckerCore.Proof := certificates p q (p ++ q)

theorem formulas_meaning (p q ns : Polynomial) :
    CubicCheckerCore.Holds (formulas p q ns) ↔ ∀ n ∈ ns, multiplicity n p = multiplicity n q := by
  induction ns with
  | nil =>
    constructor
    · intro _ n hn; cases hn
    · intro _; rfl
  | cons a ns ih =>
    constructor
    · intro h n hn
      cases hn with
      | head =>
        exact (CubicCheckerCore.countTerm_meaning a p).symm.trans (h.1.trans (CubicCheckerCore.countTerm_meaning a q))
      | tail _ hn => exact ih.1 h.2 n hn
    · intro h
      exact ⟨(CubicCheckerCore.countTerm_meaning a p).trans
          ((h a (.head _)).trans (CubicCheckerCore.countTerm_meaning a q).symm),
        ih.2 (fun n hn => h n (.tail _ hn))⟩

theorem mem_append_left (n : Exponent) (p q : Polynomial) (h : n ∈ p) : n ∈ p ++ q := by
  induction h with
  | head => exact .head _
  | tail a h ih => exact .tail a ih

theorem mem_append_right (n : Exponent) (p q : Polynomial) (h : n ∈ q) : n ∈ p ++ q := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .tail a ih

/-- The finite checked formula is exactly the full multiplicity assertion. -/
theorem formulaFor_meaning (p q : Polynomial) : CubicCheckerCore.Holds (formulaFor p q) ↔
    ∀ n, multiplicity n p = multiplicity n q := by
  constructor
  · intro h n
    cases hc : member n (p ++ q) with
    | true => exact (formulas_meaning p q (p ++ q)).1 h n (member_sound n _ hc)
    | false =>
      have hn : n ∉ p ++ q := fun hm => Bool.noConfusion
        (hc.symm.trans (member_complete n _ hm))
      exact (multiplicity_zero_of_not_mem n p (fun hp => hn (mem_append_left n p q hp))).trans
        (multiplicity_zero_of_not_mem n q (fun hq => hn (mem_append_right n p q hq))).symm
  · intro h
    exact (formulas_meaning p q (p ++ q)).2 (fun n _ => h n)

theorem multiplicity_perm {p q : Polynomial} (h : p.Perm q) (n : Exponent) :
    multiplicity n p = multiplicity n q := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun v => (if a = n then 1 else 0) + v) ih
  | swap a b p => exact Nat.add_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Remove only the first matching occurrence. -/
def remove (n : Exponent) : Polynomial → Polynomial
  | [] => []
  | a :: p => if a = n then p else a :: remove n p

theorem extract_occurrence (n : Exponent) (p : Polynomial) (h : n ∈ p) :
    p.Perm (n :: remove n p) := by
  induction p with
  | nil => cases h
  | cons a p ih =>
    by_cases ha : a = n
    · subst a
      change (n :: p).Perm (n :: (if n = n then p else n :: remove n p))
      rw [if_pos rfl]
    · have hp : n ∈ p := by
        cases h with
        | head => exact False.elim (ha rfl)
        | tail _ h => exact h
      change (a :: p).Perm (n :: (if a = n then p else a :: remove n p))
      rw [if_neg ha]
      exact (List.Perm.cons a (ih hp)).trans (List.Perm.swap n a _)

theorem mem_of_multiplicity_ne_zero (n : Exponent) (p : Polynomial) (h : multiplicity n p ≠ 0) :
    n ∈ p := by
  induction p with
  | nil => exact False.elim (h rfl)
  | cons a p ih =>
    by_cases ha : a = n
    · exact ha ▸ List.Mem.head p
    · apply List.Mem.tail a
      apply ih
      intro hz
      apply h
      change (if a = n then 1 else 0) + multiplicity n p = 0
      rw [if_neg ha, hz]

theorem perm_of_multiplicity (p q : Polynomial)
    (h : ∀ n, multiplicity n p = multiplicity n q) : p.Perm q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact .nil
    | cons a q =>
      have hz := (h a).symm
      change (if a = a then 1 else 0) + multiplicity a q = 0 at hz
      rw [if_pos rfl] at hz
      exact False.elim (ProductCertificateCore.one_add_ne_zero _ hz)
  | cons a p ih =>
    have hne : multiplicity a q ≠ 0 := by
      intro hz
      have he := (h a).trans hz
      change (if a = a then 1 else 0) + multiplicity a p = 0 at he
      rw [if_pos rfl] at he
      exact ProductCertificateCore.one_add_ne_zero _ he
    have hex := extract_occurrence a q (mem_of_multiplicity_ne_zero a q hne)
    have ht : ∀ n, multiplicity n p = multiplicity n (remove a q) := by
      intro n
      exact ProductCertificateCore.cancel_add_left _ _ _ ((h n).trans (multiplicity_perm hex n))
    exact (List.Perm.cons a (ih (remove a q) ht)).trans hex.symm

theorem permutation_of_formula (p q : Polynomial) (h : CubicCheckerCore.Holds (formulaFor p q)) : p.Perm q :=
  perm_of_multiplicity p q ((formulaFor_meaning p q).1 h)

theorem certified_permutation (p q : Polynomial) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof (formulaFor p q) = true) : p.Perm q :=
  permutation_of_formula p q (CubicCheckerCore.check_sound _ _ h)


/-- A signed polynomial is a difference only at the later ring interpretation. -/
abbrev SignedPolynomial := Polynomial × Polynomial
abbrev Triple (α : Type u) := α × α × α

def sZero : SignedPolynomial := ([], [])
def sOne : SignedPolynomial := ([(0, 0)], [])
def sX : SignedPolynomial := ([(1, 0)], [])
def sY : SignedPolynomial := ([(0, 1)], [])
def sAdd (p q : SignedPolynomial) : SignedPolynomial := (p.1 ++ q.1, p.2 ++ q.2)
def sSub (p q : SignedPolynomial) : SignedPolynomial := (p.1 ++ q.2, p.2 ++ q.1)
def sMul (p q : SignedPolynomial) : SignedPolynomial :=
  (multiply p.1 q.1 ++ multiply p.2 q.2, multiply p.1 q.2 ++ multiply p.2 q.1)

/-- The three alternating minors, with exactly the signs of crossProduct. -/
def cross (p q : Triple SignedPolynomial) : Triple SignedPolynomial :=
  (sSub (sMul p.2.1 q.2.2) (sMul p.2.2 q.2.1),
   sSub (sMul p.2.2 q.1) (sMul p.1 q.2.2),
   sSub (sMul p.1 q.2.1) (sMul p.2.1 q.1))

set_option genInjectivity false in
inductive Kind where
  | point | line
set_option genInjectivity false in
inductive Atom where
  | origin | xInfinity | yInfinity | calibration | left | right
set_option genInjectivity false in
inductive Construction : Kind → Type
  | atom : Atom → Construction .point
  | join : Construction .point → Construction .point → Construction .line
  | meet : Construction .line → Construction .line → Construction .point

def eval (ρ : Atom → Triple SignedPolynomial) : {k : Kind} → Construction k → Triple SignedPolynomial
  | _, .atom a => ρ a
  | _, .join p q => cross (eval ρ p) (eval ρ q)
  | _, .meet p q => cross (eval ρ p) (eval ρ q)

def O : Construction .point := .atom .origin
def X : Construction .point := .atom .xInfinity
def Y : Construction .point := .atom .yInfinity
def S : Construction .point := .atom .calibration
def A : Construction .point := .atom .left
def B : Construction .point := .atom .right

def xAxis : Construction .line := .join O X
def yAxis : Construction .line := .join O Y
def infinity : Construction .line := .join X Y

/-- Unit points are constructed from the fourth calibrated frame point. -/
def I : Construction .point := .meet (.join Y S) xAxis
def U : Construction .point := .meet (.join S X) yAxis
def upper : Construction .line := .join U X

def raise (p : Construction .point) : Construction .point :=
  .meet upper (.join p Y)

def addRecipe (p q : Construction .point) : Construction .point :=
  .meet (.join (raise q) (.meet (.join U p) infinity)) xAxis

def negRecipe (p : Construction .point) : Construction .point :=
  .meet xAxis (.join U (.meet (.join O (raise p)) infinity))

def mulRecipe (p q : Construction .point) : Construction .point :=
  let diagonal := .meet infinity (.join I U)
  let ordinate := .meet (.join q diagonal) yAxis
  let productPoint := .meet (.join ordinate X) (.join O (raise p))
  .meet xAxis (.join productPoint Y)

def addConstruction : Construction .point := addRecipe A B
def negConstruction : Construction .point := negRecipe A
def subConstruction : Construction .point := addRecipe A (negRecipe B)
def mulConstruction : Construction .point := mulRecipe A B


def symbolicFrame : Atom → Triple SignedPolynomial
  | .origin => (sOne, sZero, sZero)
  | .xInfinity => (sZero, sOne, sZero)
  | .yInfinity => (sZero, sZero, sOne)
  | .calibration => (sOne, sOne, sOne)
  | .left => (sOne, sX, sZero)
  | .right => (sOne, sY, sZero)

def addOutput := eval symbolicFrame addConstruction
def mulOutput := eval symbolicFrame mulConstruction
def addTarget : Triple SignedPolynomial := (sOne, sAdd sX sY, sZero)
def mulTarget : Triple SignedPolynomial := (sOne, sMul sX sY, sZero)

def balancedLeft (p q : SignedPolynomial) := p.1 ++ q.2
def balancedRight (p q : SignedPolynomial) := p.2 ++ q.1

def coordinateFormula (p q : SignedPolynomial) : CubicCheckerCore.Formula :=
  formulaFor (balancedLeft p q) (balancedRight p q)
def coordinateCertificate (p q : SignedPolynomial) : CubicCheckerCore.Proof :=
  certificateFor (balancedLeft p q) (balancedRight p q)
def tripleFormula (p q : Triple SignedPolynomial) : CubicCheckerCore.Formula :=
  .conj (coordinateFormula p.1 q.1)
    (.conj (coordinateFormula p.2.1 q.2.1) (coordinateFormula p.2.2 q.2.2))
def tripleCertificate (p q : Triple SignedPolynomial) : CubicCheckerCore.Proof :=
  .conj (coordinateCertificate p.1 q.1)
    (.conj (coordinateCertificate p.2.1 q.2.1) (coordinateCertificate p.2.2 q.2.2))

def additionFormula := tripleFormula addOutput addTarget
def additionCertificate := tripleCertificate addOutput addTarget
def multiplicationFormula := tripleFormula mulOutput mulTarget
def multiplicationCertificate := tripleCertificate mulOutput mulTarget

/-- Acceptance is computed from the actual symbolic AST, not from a coordinate theorem. -/
theorem addition_accepted :
    CubicCheckerCore.check additionCertificate additionFormula = true := by decide

theorem multiplication_accepted :
    CubicCheckerCore.check multiplicationCertificate multiplicationFormula = true := by decide

/-- Any accepted coefficient certificate gives balanced equality under every
explicitly supplied semiring interpretation. No subtraction is needed here. -/
theorem coordinate_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (p q : SignedPolynomial) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (coordinateFormula p q) = true) :
    PolynomialSemanticsCore.evaluate I x y (balancedLeft p q) =
      PolynomialSemanticsCore.evaluate I x y (balancedRight p q) :=
  PolynomialSemanticsCore.evaluate_perm I x y
    (certified_permutation _ _ certificate h)

def Balanced {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (p q : SignedPolynomial) : Prop :=
  PolynomialSemanticsCore.evaluate I x y (balancedLeft p q) =
    PolynomialSemanticsCore.evaluate I x y (balancedRight p q)

theorem coordinate_of_truth {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (p q : SignedPolynomial) (h : CubicCheckerCore.Holds (coordinateFormula p q)) :
    Balanced I x y p q :=
  PolynomialSemanticsCore.evaluate_perm I x y (permutation_of_formula _ _ h)

theorem triple_of_truth {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (p q : Triple SignedPolynomial)
    (h : CubicCheckerCore.Holds (tripleFormula p q)) :
    Balanced I x y p.1 q.1 ∧ Balanced I x y p.2.1 q.2.1 ∧ Balanced I x y p.2.2 q.2.2 := by
  exact ⟨coordinate_of_truth I x y _ _ h.1,
    coordinate_of_truth I x y _ _ h.2.1, coordinate_of_truth I x y _ _ h.2.2⟩

/-- Keep the semantic theorem available directly from formula truth so an
arbitrary accepted inherited code need not be decoded into a core proof tree. -/
theorem triple_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (p q : Triple SignedPolynomial) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (tripleFormula p q) = true) :
    Balanced I x y p.1 q.1 ∧ Balanced I x y p.2.1 q.2.1 ∧ Balanced I x y p.2.2 q.2.2 :=
  triple_of_truth I x y p q (CubicCheckerCore.check_sound certificate (tripleFormula p q) h)

theorem certified_addition {α : Type u} (I : PolynomialSemanticsCore.Interpretation α) (x y : α) :
    Balanced I x y addOutput.1 addTarget.1 ∧
      Balanced I x y addOutput.2.1 addTarget.2.1 ∧
      Balanced I x y addOutput.2.2 addTarget.2.2 :=
  triple_of_accepted I x y _ _ additionCertificate addition_accepted

theorem certified_multiplication {α : Type u} (I : PolynomialSemanticsCore.Interpretation α) (x y : α) :
    Balanced I x y mulOutput.1 mulTarget.1 ∧
      Balanced I x y mulOutput.2.1 mulTarget.2.1 ∧
      Balanced I x y mulOutput.2.2 mulTarget.2.2 :=
  triple_of_accepted I x y _ _ multiplicationCertificate multiplication_accepted

end Concise.IncidenceCertificateCore
