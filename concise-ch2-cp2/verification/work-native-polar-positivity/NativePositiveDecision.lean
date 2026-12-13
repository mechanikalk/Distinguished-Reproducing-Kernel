import NativePositivePrinciples

/-! A consequence of representing the three principles at the geometric
solution. Two Boolean labels become related when P holds. Lifting the
test "true or P" distinguishes the classes unless P holds. A uniform
selector supplies representatives, whose Boolean equality decides the
case split inside Prop. This construction yields no decision algorithm
for arbitrary propositions. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.LocalBook
theorem split_of_principles (pe : PropEquality)
    (rq : RelatedQuotients.{1}) (cw : ChoiceWitness.{1}) (P : Prop) : P ∨ ¬ P := by
  let r := fun a b : Bool => a=b ∨ P
  let f := fun a : Bool => a=true ∨ P
  have respects (a b : Bool) (h : r a b) : f a=f b := by
    rcases h with eq|hp
    · exact congrArg f eq
    · exact pe ⟨fun _ => .inr hp,fun _ => .inr hp⟩
  have coincide : Quot.mk r true=Quot.mk r false ↔ P := by
    refine ⟨fun he => ?_,fun hp => rq (r:=r) (.inr hp)⟩
    have eq : f true=f false := congrArg (Quot.lift f respects) he
    exact (show f false from eq ▸ (show f true from .inl rfl)).resolve_left
      (fun e => Bool.noConfusion e)
  obtain ⟨choose⟩ := cw
  have fiber (q : Quot r) : Nonempty {b : Bool // Quot.mk r b = q} :=
    by
      induction q using Quot.ind with
      | _ b => exact ⟨⟨b,rfl⟩⟩
  let pick : Quot r → Bool := fun q => (choose (fiber q)).val
  have right (q : Quot r) : Quot.mk r (pick q)=q := (choose (fiber q)).property
  by_cases eq : pick (Quot.mk r true)=pick (Quot.mk r false)
  · exact .inl (coincide.mp ((right _).symm.trans ((congrArg (Quot.mk r) eq).trans (right _))))
  · exact .inr (fun hp => eq (congrArg pick (coincide.mpr hp)))

variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem InfiniteEquation.split_of_representations
    (solution : InfiniteEquation (unionMeaning Q e f i))
    (pe : ∃ j, unionMeaning Q e f i j ↔ PropEquality)
    (rq : ∃ k, unionMeaning Q e f i k ↔ RelatedQuotients.{1})
    (cw : ∃ m, unionMeaning Q e f i m ↔ ChoiceWitness.{1}) :
    ∀ P : Prop, P ∨ ¬ P := by
  obtain ⟨a,b,c⟩ := solution.principles_somewhere.mp ⟨pe,rq,cw⟩
  exact split_of_principles a b c

#print axioms split_of_principles
#print axioms InfiniteEquation.split_of_representations
end Concise.NativeIncidenceDiagram.LocalBook
