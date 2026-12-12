import NativeElementaryConsistency
import NativeConstructiveSelection

/-! On the given update, meaning at five addresses determines the full
assignment, the dimension, and the truth of the entire line predicate.
No geometric carrier occurs in this theorem. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeFiveReadings
open NativeDirectUpdate NativeIncidenceClaims NativeJointConsistency
variable {α : Type} {m : Nat} {L : α → Prop} {t : α} {b : Nat → Bool}

def Reads (b : Nat → Bool) (m : Nat) (L : α → Prop) (t : α) : Prop :=
  (b nonempty=true ↔ m≠0) ∧ (b notOne=true ↔ m≠1) ∧ (b bounded=true ↔ m≤2) ∧
  (b lineZero=true ↔ ∀ s, L s) ∧ (b incident=true ↔ L t)

private theorem dimension (h0 : m≠0) (h1 : m≠1) (h2 : m≤2) : m=2 := by
  cases m with
  | zero => exact False.elim (h0 rfl)
  | succ n =>
    cases n with
    | zero => exact False.elim (h1 rfl)
    | succ k =>
      have hk := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h2)
      exact congrArg (fun n => n+2) (Nat.eq_zero_of_le_zero hk)

theorem forced (hf : Fixed b) (hr : Reads b m L t) :
    (∀ i, b i=fullBits i) ∧ m=2 ∧ ∀ s, L s := by
  have hc := NativeElementaryConsistency.necessary_of_five m L t
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  have eq := NativeConstructiveSelection.unique hf hc
  exact ⟨eq,dimension (hr.1.mp (eq 11)) (hr.2.1.mp (eq 12)) (hr.2.2.1.mp (eq 15)),
    hr.2.2.2.1.mp (eq 25)⟩

private theorem sameAll (p q : Nat → Bool) (h : ∀ i, p i=q i) (xs : List Nat) :
    xs.all p=xs.all q := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change (p a && l.all p)=(q a && l.all q)
    exact congrArg₂ Bool.and (h a) ih

private theorem sameAny {X : Type} (p q : X → Bool) (h : ∀ i, p i=q i) (xs : List X) :
    xs.any p=xs.any q := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change (p a || l.any p)=(q a || l.any q)
    exact congrArg₂ Bool.or (h a) ih

theorem transfer {c : Nat → Bool} (h : ∀ i, b i=c i) (hc : Fixed c) : Fixed b := by
  intro i
  have eq : step b i=step c i := by
    unfold step
    apply sameAny
    exact fun r => congrArg (fun x => decide (r.2=i) && x) (sameAll _ _ h r.1)
  exact eq.trans ((hc i).trans (h i).symm)

/-- The conditions also suffice, with agreement at each address. -/
theorem classification :
    (Fixed b ∧ Reads b m L t) ↔ ((∀ i, b i=fullBits i) ∧ m=2 ∧ ∀ s, L s) := by
  constructor
  · exact fun h => forced h.1 h.2
  · intro h
    have ha := h.1
    have h2 := h.2.1
    have hl := h.2.2
    subst m
    exact ⟨transfer ha NativeConstructiveSelection.exists_full.1,
      ⟨fun _ => by decide,fun _ => ha 11⟩,⟨fun _ => by decide,fun _ => ha 12⟩,
      ⟨fun _ => .refl,fun _ => ha 15⟩,⟨fun _ => hl,fun _ => ha 25⟩,
      ⟨fun _ => hl t,fun _ => ha 3⟩⟩

#print axioms dimension
#print axioms forced
#print axioms transfer
#print axioms classification
end Concise.NativeFiveReadings
