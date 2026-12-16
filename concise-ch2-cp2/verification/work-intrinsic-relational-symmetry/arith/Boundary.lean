namespace Concise.Front

universe u_1 u_2 u_3

/- These are types, read directly from the prior constants. No prior proof is used. -/
def unaryCompatibility : Prop := oldType% Quot.map._proof_1
def binaryCompatibility : Prop := oldType% Quotient.map₂._proof_1

def relationSound : Prop :=
  ∀ {α : Sort u_1} {r : α → α → Prop} {a b}, r a b → Quot.mk r a = Quot.mk r b

def setoidSound : Prop :=
  ∀ {α : Sort u_1} [s : Setoid α] {a b : α}, a ≈ b → Quot.mk s.r a = Quot.mk s.r b

theorem unaryBoundary : unaryCompatibility.{u_1,u_1} ↔ relationSound.{u_1} := by
  constructor
  · intro h α r a b p
    exact @h α α r r (fun x => x) (fun {_ _} t => t) a b p
  · intro h α β r s f p a b e
    exact h (p e)

theorem binaryBoundary : binaryCompatibility.{u_1,u_1,u_1} ↔ setoidSound.{u_1} := by
  constructor
  · intro h α s a b p
    exact @h α α s s α s (fun x _ => x) (fun {_ _} t {_ _} _ => t) a a b b p p
  · intro h α β s t γ u f p a b c d e k
    exact @h γ u _ _ (p e k)

theorem relationImpliesSetoid (h : relationSound.{u_1}) : setoidSound.{u_1} :=
  fun {_} [_] {_ _} p => h p

def forgetInverse : Prop := oldType% EquivLike.toFunLike._proof_1

def inverseUnique : Prop :=
  ∀ {α β : Type u_1} (f : α → β) (g h : β → α),
    Function.LeftInverse g f → Function.RightInverse g f →
    Function.LeftInverse h f → Function.RightInverse h f → g = h

theorem inverseBoundary :
    forgetInverse.{u_1+1,u_1+1,u_1+1} ↔ inverseUnique.{u_1} := by
  constructor
  · intro k α β f g h l r m n
    let E := {j : β → α // Function.LeftInverse j f ∧ Function.RightInverse j f}
    let equiv : EquivLike E α β := {
      coe := fun _ => f
      inv := fun e => e.val
      left_inv := fun e => e.property.1
      right_inv := fun e => e.property.2
      coe_injective' := by
        intro e t _ w
        cases e; cases t; cases w; rfl }
    exact congrArg (fun e : E => e.val) (@k E α β equiv ⟨g,l,r⟩ ⟨h,m,n⟩ rfl)
  · intro k E α β inst e g t
    apply inst.coe_injective' e g t
    have l := inst.left_inv e
    have r := inst.right_inv e
    rw [t] at l r
    exact k _ _ _ l r (inst.left_inv g) (inst.right_inv g)

def parameterConclusion : Prop := oldType% Concise.NativeFiniteSumSemantics.allParameters_self
def frameConclusion : Prop := oldType% Concise.NativeFrameKernelMeaning.allParameters_self
def returnConclusion : Prop := oldType% Concise.NativeKernelReturnProblemMeaning.allParameters_self

def selfUpdate : Prop := ∀ (ρ : Nat → Complex) (i : Nat), Function.update ρ i (ρ i) = ρ

theorem parameterBoundary : parameterConclusion ↔ selfUpdate := by
  constructor
  · intro h ρ i
    let body := fun σ : Nat → Complex => Function.update ρ i (σ i) = σ
    apply h [i] body ρ
    intro z
    change Function.update ρ i (Function.update ρ i z i) = Function.update ρ i z
    have e : Function.update ρ i z i = z := by
      unfold Function.update
      rw [dif_pos rfl]
    rw [e]
  · intro h indices body ρ p
    induction indices generalizing ρ with
    | nil => exact p
    | cons i is ih =>
      have t := ih _ (p (ρ i))
      rw [h] at t
      exact t

theorem frameBoundary : frameConclusion ↔ selfUpdate := parameterBoundary
theorem returnBoundary : returnConclusion ↔ selfUpdate := parameterBoundary

def pointConclusion : Prop := oldType% Concise.ProjectiveArithmetic.numberPoint_ne_zero
def chartConclusion : Prop := oldType% Concise.ProjectiveInterpretation.ofComplex._proof_1
def momentConclusion : Prop := oldType% Concise.AffineStabilizerMoment.affineLift_nonzero
def metricConclusion : Prop := oldType% Concise.SignedMetricReadout.affineLift_nonzero

def separatesConstants : Prop := (1:Complex) ≠ 0

def tailConclusion : Prop := oldType% Concise.TrianglePhase.affineTail_lift

theorem zeroVector (t : tailConclusion) (e : (1:Complex) = 0) :
    Matrix.vecCons (1:Complex) (Matrix.vecCons 0 (Matrix.vecCons 0 Matrix.vecEmpty)) = (0:Fin 3 → Complex) :=
  t 0 e.symm

theorem pointBoundary (t : tailConclusion) : pointConclusion ↔ separatesConstants := by
  constructor
  · intro h e
    apply h 0
    exact zeroVector t e
  · exact fun h a e => h (congrFun e 0)

theorem chartBoundary : chartConclusion ↔ separatesConstants :=
  ⟨fun h => (h 0).1,fun h _ => ⟨h,rfl⟩⟩

theorem momentBoundary (t : tailConclusion) : momentConclusion ↔ separatesConstants := by
  constructor
  · intro h e
    apply h 0
    exact zeroVector t e
  · exact fun h a e => h (congrFun e 0)

theorem metricBoundary (t : tailConclusion) : metricConclusion ↔ separatesConstants := momentBoundary t

def residual : Prop := parameterConclusion ∧ frameConclusion ∧ returnConclusion ∧
  pointConclusion ∧ chartConclusion ∧ momentConclusion ∧ metricConclusion ∧ tailConclusion

theorem residualReduction : residual ↔ selfUpdate ∧ separatesConstants ∧ tailConclusion := by
  constructor
  · intro h
    exact ⟨parameterBoundary.mp h.1, chartBoundary.mp h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · rintro ⟨a,b,t⟩
    exact ⟨parameterBoundary.mpr a,frameBoundary.mpr a,returnBoundary.mpr a,
      (pointBoundary t).mpr b, chartBoundary.mpr b,(momentBoundary t).mpr b,(metricBoundary t).mpr b,t⟩

end Concise.Front
