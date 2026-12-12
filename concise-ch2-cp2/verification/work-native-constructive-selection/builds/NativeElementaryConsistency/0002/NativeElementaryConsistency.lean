import NativeIncidenceCalculus

/-! The elementary consistency test needs only three facts about one
dimension and two readings of one line predicate. Its specialization to
the geometric interpretation retains the dependencies of that carrier. -/
set_option genInjectivity false
namespace Concise.NativeElementaryConsistency
open NativeJointConsistency (consistent)

private theorem both {a b : Bool} (ha : a=true) (hb : b=true) : (a && b)=true := by
  cases ha
  cases hb
  rfl

private theorem left {a b : Bool} (ha : a=true) : (a || b)=true := by
  cases ha
  rfl

private theorem right {a b : Bool} (hb : b=true) : (a || b)=true := by
  cases hb
  cases a <;> rfl

private def isZero : Nat → Prop
  | 0 => True
  | _ + 1 => False

private theorem positive (n : Nat) : n+1 ≠ 0 :=
  fun h => Eq.ndrec (motive := isZero) True.intro h.symm

private theorem aboveOne (n : Nat) : n+2 ≠ 1 :=
  fun h => positive n (congrArg Nat.pred h)

theorem necessary_of_five {b : Nat → Bool} {α : Type} (m : Nat) (L : α → Prop) (t : α)
    (h11 : b 11=true ↔ m≠0) (h12 : b 12=true ↔ m≠1) (h15 : b 15=true ↔ m≤2)
    (h25 : b 25=true ↔ ∀ s, L s) (h3 : b 3=true ↔ L t) :
    consistent b=true := by
  have dims : ((b 11 || b 12) && (b 12 || b 15))=true := by
    cases m with
    | zero =>
      have hn := h12.mpr Nat.zero_ne_one
      exact both (right hn) (left hn)
    | succ n =>
      apply both (left (h11.mpr (positive n)))
      cases n with
      | zero => exact right (h15.mpr (.step .refl))
      | succ k => exact left (h12.mpr (aboveOne k))
  have line : (!b 25 || b 3)=true := by
    cases h : b 25 with
    | false => rfl
    | true => exact right (h3.mpr (h25.mp h t))
  exact both dims line

theorem necessary {b : Nat → Bool} (h : NativeGeometricClaims.Realized b) :
    consistent b=true := by
  obtain ⟨m,u,v,_,hb⟩ := h
  exact necessary_of_five m
    (fun s => NativeRelationSelection.orthogonal (NativeIncidence.line u v s) u) 1
    (hb 11) (hb 12) (hb 15) (hb 25) (hb 3)

#print axioms positive
#print axioms aboveOne
#print axioms necessary_of_five
#print axioms NativeGeometricClaims.Realized
#print axioms necessary
end Concise.NativeElementaryConsistency
