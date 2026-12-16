import Init
import Concise.PolynomialSemanticsCore
import Concise.CubicCheckerCore

/-!
# Checked reordering of finite products

A word names the factors in a finite product. Its certificate checks each
variable's multiplicity using the existing constructive closed-arithmetic
checker. The finite formula is equivalent to equality of all multiplicities;
a constructive occurrence-removal argument turns that equality into a list
permutation. Product equality then follows from the explicitly supplied
interpretation's multiplication laws. No complex construction is assumed.
-/

namespace Concise.ProductCertificateCore

open PolynomialSemanticsCore (Interpretation)

abbrev Word := List Nat

def multiplicity (n : Nat) : Word → Nat
  | [] => 0
  | a :: p => (if a = n then 1 else 0) + multiplicity n p

def countTerm (n : Nat) : Word → CubicCheckerCore.Term
  | [] => .lit 0
  | a :: p => .plus (.lit (if a = n then 1 else 0)) (countTerm n p)

theorem countTerm_meaning (n : Nat) (p : Word) :
    CubicCheckerCore.evalTerm (countTerm n p) = multiplicity n p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun v => (if a = n then 1 else 0) + v) ih

def formulas (p q : Word) : Word → CubicCheckerCore.Formula
  | [] => .equal (.lit 0) (.lit 0)
  | n :: ns => .conj (.equal (countTerm n p) (countTerm n q)) (formulas p q ns)

def certificates (p q : Word) : Word → CubicCheckerCore.Proof
  | [] => .refl (.lit 0)
  | n :: ns => .conj (.closed (countTerm n p) (countTerm n q)) (certificates p q ns)

/-- Checking p++q covers every variable that occurs in either product. -/
def formulaFor (p q : Word) : CubicCheckerCore.Formula := formulas p q (p ++ q)
def certificateFor (p q : Word) : CubicCheckerCore.Proof := certificates p q (p ++ q)

theorem formulas_meaning (p q ns : Word) :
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
        exact (countTerm_meaning a p).symm.trans (h.1.trans (countTerm_meaning a q))
      | tail _ hn => exact ih.1 h.2 n hn
    · intro h
      exact ⟨(countTerm_meaning a p).trans
          ((h a (.head _)).trans (countTerm_meaning a q).symm),
        ih.2 (fun n hn => h n (.tail _ hn))⟩

def member (n : Nat) : Word → Bool
  | [] => false
  | a :: p => if n = a then true else member n p

theorem member_sound (n : Nat) (p : Word) (h : member n p = true) : n ∈ p := by
  induction p with
  | nil => cases h
  | cons a p ih =>
    by_cases ha : n = a
    · exact ha ▸ List.Mem.head p
    · change (if n = a then true else member n p) = true at h
      rw [if_neg ha] at h
      exact .tail _ (ih h)

theorem member_complete (n : Nat) (p : Word) (h : n ∈ p) : member n p = true := by
  induction h with
  | head => exact if_pos rfl
  | tail a h ih =>
    change (if n = a then true else member n _) = true
    by_cases ha : n = a
    · exact if_pos ha
    · exact (if_neg ha).trans ih

theorem multiplicity_zero_of_not_mem (n : Nat) (p : Word) (h : n ∉ p) :
    multiplicity n p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a ≠ n := fun he => h (he ▸ List.Mem.head p)
    have hp : n ∉ p := fun he => h (.tail _ he)
    change (if a = n then 1 else 0) + multiplicity n p = 0
    rw [if_neg ha, ih hp]

theorem mem_append_left (n : Nat) (p q : Word) (h : n ∈ p) : n ∈ p ++ q := by
  induction h with
  | head => exact .head _
  | tail a h ih => exact .tail a ih

theorem mem_append_right (n : Nat) (p q : Word) (h : n ∈ q) : n ∈ p ++ q := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .tail a ih

/-- The finite checked formula is exactly the full multiplicity assertion. -/
theorem formulaFor_meaning (p q : Word) : CubicCheckerCore.Holds (formulaFor p q) ↔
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

theorem certificates_infer (p q ns : Word)
    (h : ∀ n ∈ ns, CubicCheckerCore.checkClosed (countTerm n p) (countTerm n q) = true) :
    CubicCheckerCore.infer (certificates p q ns) = some (formulas p q ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    exact CubicCheckerCore.infer_conj_of_infers
      (CubicCheckerCore.infer_closed_of_checked _ _ (h n (.head _)))
      (ih (fun a ha => h a (.tail _ ha)))

/-- Structural certificate assembly from a computed finite list of checks. -/
theorem certificateFor_infers_of_checked (p q : Word)
    (h : (p ++ q).all (fun n => CubicCheckerCore.checkClosed (countTerm n p) (countTerm n q)) = true) :
    CubicCheckerCore.infer (certificateFor p q) = some (formulaFor p q) :=
  certificates_infer p q (p ++ q) (CubicCheckerCore.all_true_at _ _ h)

theorem multiplicity_perm {p q : Word} (h : p.Perm q) (n : Nat) :
    multiplicity n p = multiplicity n q := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun v => (if a = n then 1 else 0) + v) ih
  | swap a b p => exact Nat.add_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Remove only the first matching occurrence. -/
def remove (n : Nat) : Word → Word
  | [] => []
  | a :: p => if a = n then p else a :: remove n p

theorem extract_occurrence (n : Nat) (p : Word) (h : n ∈ p) :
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

theorem mem_of_multiplicity_ne_zero (n : Nat) (p : Word) (h : multiplicity n p ≠ 0) :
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

theorem one_add_ne_zero (n : Nat) : 1 + n ≠ 0 :=
  fun h => Nat.noConfusion ((Nat.add_comm n 1).trans h)

/-- Direct induction avoids the pinned library's propositional-extensionality
dependency in its addition-cancellation proof. -/
theorem cancel_add_left (n a b : Nat) (h : n + a = n + b) : a = b := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

/-- Construct the permutation by extracting one matching occurrence at a
time; no count/permutation equivalence from an external library is assumed. -/
theorem perm_of_multiplicity (p q : Word)
    (h : ∀ n, multiplicity n p = multiplicity n q) : p.Perm q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact .nil
    | cons a q =>
      have hz := (h a).symm
      change (if a = a then 1 else 0) + multiplicity a q = 0 at hz
      rw [if_pos rfl] at hz
      exact False.elim (one_add_ne_zero _ hz)
  | cons a p ih =>
    have hne : multiplicity a q ≠ 0 := by
      intro hz
      have he := (h a).trans hz
      change (if a = a then 1 else 0) + multiplicity a p = 0 at he
      rw [if_pos rfl] at he
      exact one_add_ne_zero _ he
    have hex := extract_occurrence a q (mem_of_multiplicity_ne_zero a q hne)
    have ht : ∀ n, multiplicity n p = multiplicity n (remove a q) := by
      intro n
      exact cancel_add_left _ _ _ ((h n).trans (multiplicity_perm hex n))
    exact (List.Perm.cons a (ih (remove a q) ht)).trans hex.symm

theorem permutation_of_formula (p q : Word) (h : CubicCheckerCore.Holds (formulaFor p q)) : p.Perm q :=
  perm_of_multiplicity p q ((formulaFor_meaning p q).1 h)

theorem certified_permutation (p q : Word) (proof : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check proof (formulaFor p q) = true) : p.Perm q :=
  permutation_of_formula p q (CubicCheckerCore.check_sound _ _ h)

theorem formulaFor_iff_perm (p q : Word) : CubicCheckerCore.Holds (formulaFor p q) ↔ p.Perm q :=
  ⟨permutation_of_formula p q, fun h => (formulaFor_meaning p q).2 (multiplicity_perm h)⟩

/-- The generated certificate succeeds exactly for reorderings. The concrete
certificates below establish acceptance by computation, without this premise. -/
theorem certificateFor_accepted_iff (p q : Word) :
    CubicCheckerCore.check (certificateFor p q) (formulaFor p q) = true ↔ p.Perm q := by
  constructor
  · exact certified_permutation p q (certificateFor p q)
  · intro h
    apply CubicCheckerCore.check_of_infer
    apply certificates_infer p q (p ++ q)
    intro n _
    exact decide_eq_true ((countTerm_meaning n p).trans
      ((multiplicity_perm h n).trans (countTerm_meaning n q).symm))

/-- Interpret a word by the supplied multiplication and unit. -/
def evaluate {α : Type u} (I : Interpretation α) (values : Nat → α) : Word → α
  | [] => I.one
  | a :: p => I.mul (values a) (evaluate I values p)

theorem evaluate_perm {α : Type u} (I : Interpretation α) (values : Nat → α)
    {p q : Word} (h : p.Perm q) : evaluate I values p = evaluate I values q := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (I.mul (values a)) ih
  | swap a b p =>
    change I.mul (values b) (I.mul (values a) _) = I.mul (values a) (I.mul (values b) _)
    rw [← I.mul_assoc, I.mul_comm (values b) (values a), I.mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem product_of_formula {α : Type u} (I : Interpretation α) (values : Nat → α)
    (p q : Word) (h : CubicCheckerCore.Holds (formulaFor p q)) : evaluate I values p = evaluate I values q :=
  evaluate_perm I values (permutation_of_formula p q h)

/-- Any accepted proof of the count formula certifies the interpreted product
equality. The interpretation laws remain explicit parameters. -/
theorem certified_product {α : Type u} (I : Interpretation α) (values : Nat → α)
    (p q : Word) (proof : CubicCheckerCore.Proof) (h : CubicCheckerCore.check proof (formulaFor p q) = true) :
    evaluate I values p = evaluate I values q :=
  product_of_formula I values p q (CubicCheckerCore.check_sound _ _ h)

def numerator : Word := [0, 2, 4, 1, 3, 5]
def denominator : Word := [0, 3, 4, 1, 2, 5]
def collected : Word := [0, 2, 1, 3, 4, 5]
def numeratorCertificate : CubicCheckerCore.Proof := certificateFor numerator collected
def denominatorCertificate : CubicCheckerCore.Proof := certificateFor denominator collected

theorem numerator_infers : CubicCheckerCore.infer numeratorCertificate = some (formulaFor numerator collected) :=
  certificateFor_infers_of_checked numerator collected (by decide)

theorem denominator_infers : CubicCheckerCore.infer denominatorCertificate = some (formulaFor denominator collected) :=
  certificateFor_infers_of_checked denominator collected (by decide)

theorem numerator_accepted : CubicCheckerCore.check numeratorCertificate (formulaFor numerator collected) = true :=
  CubicCheckerCore.check_of_infer _ _ numerator_infers

theorem denominator_accepted : CubicCheckerCore.check denominatorCertificate (formulaFor denominator collected) = true :=
  CubicCheckerCore.check_of_infer _ _ denominator_infers

theorem numerator_product {α : Type u} (I : Interpretation α) (values : Nat → α) :
    evaluate I values numerator = evaluate I values collected :=
  certified_product I values numerator collected numeratorCertificate numerator_accepted

theorem denominator_product {α : Type u} (I : Interpretation α) (values : Nat → α) :
    evaluate I values denominator = evaluate I values collected :=
  certified_product I values denominator collected denominatorCertificate denominator_accepted

/-- With values 0=a, 1=b, 2=conj(c), 3=conj(d), 4=H, 5=K,
the shared factor is ((a*conj(c))*b)*conj(d), followed by H*K. -/
theorem collected_evaluation {α : Type u} (I : Interpretation α) (values : Nat → α) :
    evaluate I values collected =
      I.mul (I.mul (I.mul (I.mul (values 0) (values 2)) (values 1)) (values 3))
        (I.mul (values 4) (values 5)) := by
  change I.mul (values 0) (I.mul (values 2) (I.mul (values 1)
    (I.mul (values 3) (I.mul (values 4) (I.mul (values 5) I.one))))) = _
  rw [I.mul_one, I.mul_assoc, I.mul_assoc, I.mul_assoc]

def corrupted : Word := [0, 3, 4, 1, 2, 2]

/-- Replacing factor 5 by a second factor 2 fails the actual checker. -/
theorem corrupted_rejected :
    CubicCheckerCore.check (certificateFor corrupted collected) (formulaFor corrupted collected) = false := by
  decide

end Concise.ProductCertificateCore
