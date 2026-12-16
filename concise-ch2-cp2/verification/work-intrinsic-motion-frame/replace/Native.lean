import Concise.CompatibleCertificate
import Concise.NativeUniquePairSemantics
import Concise.NativeFiniteSumSemantics

/-! Proofs on the original syntax. Decompose Boolean and list evidence
    directly and transport propositions only by implication in each direction. -/
namespace Concise.NativeUniquePairSemantics
open NativeGeometryCore NativeIdealCore NativeUniquePairCore

theorem natvClean_and (x y : Bool) (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> cases h
  exact ⟨rfl,rfl⟩

theorem independent_not_occurs_clean (i : Nat) (ts : List Term) (t : Term)
    (h : independent i ts = true) (ht : t ∈ ts) : occurs i t = false := by
  induction ht with
  | head as =>
    have ne := (natvClean_and (!occurs i t) (independent i as) h).1
    cases e : occurs i t with
    | false => rfl
    | true => exact Bool.noConfusion (congrArg Bool.not e.symm |>.trans ne)
  | tail a mem ih => exact ih (natvClean_and (!occurs i a) _ h).2

theorem equationTerms_mem_clean (e : Equation) (es : List Equation) (h : e ∈ es) :
    e.1 ∈ equationTerms es ∧ e.2 ∈ equationTerms es := by
  induction h with
  | head es => exact ⟨List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩
  | tail a mem ih =>
    exact ⟨List.Mem.tail _ (List.Mem.tail _ ih.1),List.Mem.tail _ (List.Mem.tail _ ih.2)⟩

#print axioms independent_not_occurs_clean
#print axioms equationTerms_mem_clean
end Concise.NativeUniquePairSemantics

namespace Concise.NativeFiniteSumSemantics
open NativeGeometryCore NativeUniquePairSemantics NativeFiniteSumCore

theorem natvClean_all (is : List Nat) (f : Nat → Bool) (h : is.all f = true)
    (i : Nat) (hi : i ∈ is) : f i = true := by
  induction hi with
  | head is => exact (natvClean_and (f i) (is.all f) h).1
  | tail a mem ih => exact ih (natvClean_and (f a) _ h).2

theorem scope_independent_clean (p : Problem) (h : wellScoped p = true)
    (t : Term) (ht : t ∈ scopeTerms p) :
    ∀ i ∈ p.binders, occurs i t = false := by
  have b := natvClean_and (p.parameters.all (fun i => !p.binders.contains i))
    (p.binders.all (fun i => independent i (scopeTerms p))) h
  intro i hi
  exact independent_not_occurs_clean i (scopeTerms p) t
    (natvClean_all _ _ b.2 i hi) ht

#print axioms scope_independent_clean
end Concise.NativeFiniteSumSemantics

namespace Concise.CompatibleCertificate
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

theorem natvClean_conj {P Q : Prop} {x y b : Bool} (hx : P ↔ x=b) (hy : Q ↔ y=b)
    {w : Bool} (h : (x=b ∧ y=b) ↔ w=b) : P ∧ Q ↔ w=b :=
  ⟨fun p => h.mp ⟨hx.mp p.1,hy.mp p.2⟩,
    fun p => ⟨hx.mpr (h.mpr p).1,hy.mpr (h.mpr p).2⟩⟩

theorem natvClean_disj {P Q : Prop} {x y b : Bool} (hx : P ↔ x=b) (hy : Q ↔ y=b)
    {w : Bool} (h : (x=b ∨ y=b) ↔ w=b) : P ∨ Q ↔ w=b :=
  ⟨fun p => h.mp (p.elim (fun l => .inl (hx.mp l)) (fun r => .inr (hy.mp r))),
    fun p => (h.mpr p).elim (fun l => .inl (hx.mpr l)) (fun r => .inr (hy.mpr r))⟩

theorem polarity_meaning_clean (e : Expr) (i : Fin 3) (b : Bool) (ρ : Nat → Nat) :
    numberFormula ρ (polarity e i b) ↔ bit e i = b := by
  induction e with
  | select m =>
    cases b
    · change (¬ (m i).toNat = 1) ↔ m i = false
      cases m i <;> decide
    · change (m i).toNat = 1 ↔ m i = true
      cases m i <;> decide
  | meet a c ha hc =>
    cases b
    · exact natvClean_disj (w:=bit a i && bit c i) ha hc
        (by cases bit a i <;> cases bit c i <;> decide)
    · exact natvClean_conj (w:=bit a i && bit c i) ha hc
        (by cases bit a i <;> cases bit c i <;> decide)
  | join a c ha hc =>
    cases b
    · exact natvClean_conj (w:=bit a i || bit c i) ha hc
        (by cases bit a i <;> cases bit c i <;> decide)
    · exact natvClean_disj (w:=bit a i || bit c i) ha hc
        (by cases bit a i <;> cases bit c i <;> decide)

theorem atomEquality_meaning_clean (a b : Expr) (i : Fin 3) (ρ : Nat → Nat) :
    numberFormula ρ (atomEquality a b i) ↔ bit a i = bit b i := by
  have pos := fun e => polarity_meaning_clean e i true ρ
  have neg := fun e => polarity_meaning_clean e i false ρ
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ((pos a).mp p).trans ((pos b).mp q).symm
    · exact ((neg a).mp p).trans ((neg b).mp q).symm
  intro h
  cases e : bit a i with
  | false => exact Or.inr ⟨(neg a).mpr e,(neg b).mpr (h.symm.trans e)⟩
  | true => exact Or.inl ⟨(pos a).mpr e,(pos b).mpr (h.symm.trans e)⟩

#print axioms polarity_meaning_clean
#print axioms atomEquality_meaning_clean
end Concise.CompatibleCertificate
