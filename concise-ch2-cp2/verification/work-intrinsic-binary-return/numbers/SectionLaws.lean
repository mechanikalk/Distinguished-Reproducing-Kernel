namespace Concise.Front

universe u_1 u_2 u_3

def zeroLeftLaw : Prop := oldType% Pi.addZeroClass._proof_1
def zeroRightLaw : Prop := oldType% Pi.addZeroClass._proof_2
def scalarOneLaw : Prop := oldType% Pi.mulAction._proof_2

def fiberExt : Prop :=
  ∀ {α : Type u_1} {β : α → Type u_2} {f g : ∀ x, β x}, (∀ x, f x = g x) → f = g

/-- Equip the singleton fibers over f with constant addition. -/
theorem sectionExt (law : zeroLeftLaw.{u_1,u_2} ∨ zeroRightLaw.{u_1,u_2}) :
    fiberExt.{u_1,u_2} := by
  intro α β f g p
  let T (x : α) := {y : β x // f x = y}
  let z : ∀ x, T x := fun x => ⟨f x,rfl⟩
  let t : ∀ x, T x := fun x => ⟨g x,p x⟩
  have only (x : α) (y : T x) : z x = y := by
    rcases y with ⟨v,h⟩
    cases h; rfl
  let add (x : α) : AddZeroClass (T x) := {
    zero := z x, add := fun _ _ => z x, zero_add := only x, add_zero := only x }
  have e : z=t := by
    cases law with
    | inl h => exact @h α T add t
    | inr h => exact @h α T add t
  exact congrArg (fun s : ∀ x, T x => fun x => (s x).val) e

theorem sectionLeft : zeroLeftLaw.{u_1,u_2} ↔ fiberExt.{u_1,u_2} := by
  refine ⟨fun h => sectionExt (.inl h),?_⟩
  intro ext α β m f
  exact ext (fun x => @AddZeroClass.zero_add _ (m x) (f x))

theorem sectionRight : zeroRightLaw.{u_1,u_2} ↔ fiberExt.{u_1,u_2} := by
  refine ⟨fun h => sectionExt (.inr h),?_⟩
  intro ext α β m f
  exact ext (fun x => @AddZeroClass.add_zero _ (m x) (f x))

theorem projectionSection :
    forgetInverse.{u_1+1,u_1+1,u_1+1} ↔ zeroLeftLaw.{u_1,u_1} :=
  projectionFull.trans sectionLeft.symm

theorem scalarSection : scalarOneLaw.{u_1,u_2,0} ↔ fiberExt.{u_1,u_2} := by
  constructor
  · intro h α β f g p
    let T (x : α) := {y : β x // f x = y}
    let z : ∀ x, T x := fun x => ⟨f x,rfl⟩
    let t : ∀ x, T x := fun x => ⟨g x,p x⟩
    have only (x : α) (y : T x) : z x = y := by
      rcases y with ⟨v,q⟩
      cases q; rfl
    let act (x : α) : MulAction Nat (T x) := {
      smul := fun _ _ => z x, one_smul := only x, mul_smul := fun _ _ _ => rfl }
    have e : z=t := @h α T Nat _ act t
    exact congrArg (fun s : ∀ x, T x => fun x => (s x).val) e
  · intro ext α β M m a f
    exact ext (fun x => @MulAction.one_smul _ _ m (a x) (f x))

end Concise.Front
