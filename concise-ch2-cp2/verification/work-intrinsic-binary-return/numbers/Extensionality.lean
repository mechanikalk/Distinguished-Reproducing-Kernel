namespace Concise.Front

universe u_1

def dependentExt : Prop :=
  ∀ {α : Type u_1} {β : α → Type u_1} {f g : ∀ x, β x}, (∀ x, f x = g x) → f = g

/-- The projection of a graph with singleton fibers is a bijection.
    Equal inverse sections imply equality of the original functions. -/
theorem graphExt (h : inverseUnique.{u_1}) : dependentExt.{u_1} := by
  intro α β f g p
  let T (x : α) := {y : β x // f x = y}
  let j : α → Sigma T := fun x => ⟨x, f x, rfl⟩
  let k : α → Sigma T := fun x => ⟨x, g x, p x⟩
  have m : Function.LeftInverse j Sigma.fst := by
    rintro ⟨x,y,q⟩
    cases q
    rfl
  have n : Function.LeftInverse k Sigma.fst := by
    rintro ⟨x,y,q⟩
    cases q
    have uni : ∀ (y : β x) (h : f x = y), (⟨y,h⟩ : T x) = ⟨f x,rfl⟩ :=
      fun _ h => by cases h; rfl
    exact congrArg (fun t : T x => Sigma.mk x t) (uni _ (p x))
  have e : j=k := h Sigma.fst j k m (fun _ => rfl) n (fun _ => rfl)
  let lift (r : α → Sigma T) (u : ∀ x, (r x).fst = x) (x : α) : β x :=
    (u x) ▸ (r x).snd.val
  have same : ∀ (a b : α → Sigma T) (u : ∀ x, (a x).fst = x) (v : ∀ x, (b x).fst = x),
      a=b → lift a u = lift b v := by
    intro a b u v eq
    cases eq; rfl
  exact same j k (fun _ => rfl) (fun _ => rfl) e

theorem inverseFull : inverseUnique.{u_1} ↔ dependentExt.{u_1} := by
  refine ⟨graphExt,?_⟩
  intro ext α β f g k l r m n
  apply ext
  intro i
  exact (congrArg g (n i)).symm.trans (l (k i))

theorem projectionFull :
    forgetInverse.{u_1+1,u_1+1,u_1+1} ↔ dependentExt.{u_1} :=
  inverseBoundary.trans inverseFull

theorem projectionResidual (h : forgetInverse.{1,1,1}) : residual ↔ separatesConstants := by
  have ext : typeExt := fun {_ _ _ _} p => projectionFull.mp h p
  exact ⟨fun r => (residualReduction.mp r).2.1,
    fun s => residualReduction.mpr ⟨assignmentConsequence ext,s,tailConsequence ext⟩⟩

end Concise.Front
