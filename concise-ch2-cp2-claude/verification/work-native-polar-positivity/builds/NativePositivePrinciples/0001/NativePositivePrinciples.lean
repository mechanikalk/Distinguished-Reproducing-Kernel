import NativePositiveFixed

/-! Three global principles as statements. For a selector the statement
asserts only that a uniform function exists. Its elimination below has
a propositional target.

Representation here means an equivalence of propositions at the given
interpretation. This is a weak semantic test. It records no syntactic
translation of a principle and no way to verify a proof term for it.
At a geometric solution even this test entails the principle itself. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.LocalBook
universe u
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def PropEquality : Prop :=
  ∀ {a b : Prop}, (a ↔ b) → a=b

def RelatedQuotients : Prop :=
  ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b

def ChoiceWitness : Prop :=
  Nonempty (∀ {α : Sort u}, Nonempty α → α)

/-- Quantifying over the selector can be replaced by its mere existence
when the intended conclusion is a proposition. -/
theorem ChoiceWitness.use_iff (P : Prop) :
    (ChoiceWitness.{u} → P) ↔ ((∀ {α : Sort u}, Nonempty α → α) → P) :=
  ⟨fun use choose => use ⟨choose⟩,fun use existsChoice => Nonempty.elim existsChoice use⟩

/-- When the quantified objects are propositions, ordinary propositional
elimination and proof irrelevance suffice for these two instances. -/
theorem propositional_instances : ChoiceWitness.{0} ∧ RelatedQuotients.{0} := by
  constructor
  · exact ⟨fun {_} h => Nonempty.elim h id⟩
  · intro α r a b _
    rfl

namespace InfiniteEquation
variable (solution : InfiniteEquation (unionMeaning Q e f i))
include solution

theorem address_iff (j : Nat) (P : Prop) :
    (unionMeaning Q e f i j ↔ P) ↔ P := by
  have value := infinite_nonempty_iff.mp ⟨solution,0,union_inhabited solution⟩ j
  exact ⟨fun eq => eq.mp value,fun hp => ⟨fun _ => hp,fun _ => value⟩⟩

theorem representation_iff (P : Prop) :
    (∃ j, unionMeaning Q e f i j ↔ P) ↔ P :=
  ⟨fun ⟨j,h⟩ => (solution.address_iff j P).mp h,
    fun hp => ⟨0,(solution.address_iff 0 P).mpr hp⟩⟩

theorem principles_at (j k m : Nat) :
    ((unionMeaning Q e f i j ↔ PropEquality) ↔ PropEquality) ∧
    ((unionMeaning Q e f i k ↔ RelatedQuotients.{u}) ↔ RelatedQuotients.{u}) ∧
    ((unionMeaning Q e f i m ↔ ChoiceWitness.{u}) ↔ ChoiceWitness.{u}) :=
  ⟨solution.address_iff j _,solution.address_iff k _,solution.address_iff m _⟩

theorem principles_somewhere :
    ((∃ j, unionMeaning Q e f i j ↔ PropEquality) ∧
     (∃ k, unionMeaning Q e f i k ↔ RelatedQuotients.{u}) ∧
     (∃ m, unionMeaning Q e f i m ↔ ChoiceWitness.{u})) ↔
    (PropEquality ∧ RelatedQuotients.{u} ∧ ChoiceWitness.{u}) :=
  and_congr (solution.representation_iff _)
    (and_congr (solution.representation_iff _) (solution.representation_iff _))

theorem not_all_represented :
    ¬ (∀ P : Prop, ∃ j, unionMeaning Q e f i j ↔ P) :=
  fun g => (solution.representation_iff False).mp (g False)

end InfiniteEquation

#print axioms PropEquality
#print axioms RelatedQuotients
#print axioms ChoiceWitness
#print axioms ChoiceWitness.use_iff
#print axioms propositional_instances
#print axioms InfiniteEquation.address_iff
#print axioms InfiniteEquation.representation_iff
#print axioms InfiniteEquation.principles_at
#print axioms InfiniteEquation.principles_somewhere
#print axioms InfiniteEquation.not_all_represented
end Concise.NativeIncidenceDiagram.LocalBook
