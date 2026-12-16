namespace Concise.Tagged
open LogicalStrength HelperLogic
universe u v w

/-- Reflection of equality under negation is stronger than merely
    taking the contrapositive of an implication. -/
def reflects : Prop := ∀ P Q : Prop, (¬P) = (¬Q) → P = Q

def involutive : Prop := ∀ P : Prop, (¬¬P) = P

theorem neg_collapses (negative : negativeEquality.{0}) (functions : raw23.{0,1})
    (P : Prop) : (¬P) = False ↔ ¬¬P := by
  constructor
  · exact fun eq => Eq.mp eq
  intro no
  let f : P → Bool := fun _ => true
  let g : P → Bool := fun _ => false
  have z : (true=false) = False := negative (fun h => Bool.noConfusion h)
  have ne : f ≠ g := fun eq => no (fun p => Bool.noConfusion (congrArg (fun k => k p) eq))
  exact (congrArg (fun t : Prop => P → t) z.symm).trans
    ((@functions _ _ f g).symm.trans (negative ne))

theorem double_test (negative : negativeEquality.{0}) (functions : raw23.{0,1})
    (weak : weakExcluded) (P Q : Prop) :
    (¬¬P) = (¬¬Q) ↔ ((¬P) ↔ (¬Q)) := by
  constructor
  · intro eq
    exact ⟨fun p q => Eq.mpr eq (fun nq => nq q) p,fun nq p => Eq.mp eq (fun np => np p) nq⟩
  intro rw
  rcases weak P with h|h
  · exact (neg_false negative functions _ h).trans (neg_false negative functions _ (rw.mp h)).symm
  exact congrArg Not (((neg_collapses negative functions P).mpr h).trans
    ((neg_collapses negative functions Q).mpr (fun nq => h (rw.mpr nq))).symm)

theorem double_decides (h : historical.{u,v,w}) (P : Prop) :
    ((¬¬P) = False ↔ ¬P) ∧ ((¬¬P) = (¬False) ↔ ¬¬P) ∧
      ((¬¬P) = False ∨ (¬¬P) = (¬False)) := by
  have n : negativeEquality.{0} := two_exact.mp h.1.1
  have fn : raw23.{0,1} := h.1.2.2.2.2.2.1
  have weak := (compression_lower (compression.mp h)).2.2.1
  have no : (¬P) → (¬¬P) = False := fun p => neg_false n fn _ p
  have yes : (¬¬P) → (¬¬P) = (¬False) := fun p => congrArg Not ((neg_collapses n fn P).mpr p)
  exact ⟨⟨fun eq p => Eq.mp eq (fun np => np p),no⟩,⟨fun eq => Eq.mpr eq (fun x => x),yes⟩,
    (weak P).imp no yes⟩

theorem reflected (negative : negativeEquality.{0}) (functions : raw23.{0,1})
    (weak : weakExcluded) (inv : reflects) : propEquality := by
  intro P Q eq
  have h := (double_test negative functions weak P Q).mpr
    ⟨fun np q => np (eq.mpr q),fun nq p => nq (eq.mp p)⟩
  exact inv _ _ (inv _ _ h)

theorem simplify (h : involutive) : reflects := by
  intro P Q eq
  exact (h P).symm.trans ((congrArg Not eq).trans (h Q))

theorem reflection_exact :
    historical.{u,v,w} ∧ reflects ↔ propEquality ∧
      pointwise.{v,w} ∧ pointwise.{1,u+1} ∧ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · rintro ⟨data,inv⟩
    have weak := (compression_lower (compression.mp data)).2.2.1
    have pe := reflected (two_exact.mp data.1.1) data.1.2.2.2.2.2.1 weak inv
    exact ⟨pe,(historical_relative pe).mp data⟩
  rintro ⟨pe,fe,ext,em⟩
  refine ⟨(historical_relative pe).mpr ⟨fe,ext,em⟩,simplify ?_⟩
  intro P
  exact pe _ _ ⟨fun nn => (em P).resolve_right nn,fun p n => n p⟩

theorem residual (h : historical.{u,v,w}) :
    (propEquality ↔ reflects) ∧ (reflects ↔ involutive) := by
  have r : reflects → propEquality := fun inv => (reflection_exact.mp ⟨h,inv⟩).1
  have d : propEquality → involutive := by
    intro pe P
    have em := ((historical_relative pe).mp h).2.2
    exact pe _ _ ⟨fun nn => (em P).resolve_right nn,fun p n => n p⟩
  exact ⟨⟨fun pe => simplify (d pe),r⟩,⟨fun inv => d (r inv),simplify⟩⟩
end Concise.Tagged
