import NativeIndependentChecks

/-! Pointwise uniqueness for the actual forty rules, without searching
the seven assignments. Each inference below reduces the given table
at a single address. -/
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace Concise.NativeConstructiveSelection
open NativeDirectUpdate NativeIncidenceClaims NativeJointConsistency

private theorem pair {x y : Bool} (hx : x=true) (hy : y=true) : (x && y)=true := by
  cases hx
  cases hy
  rfl

private theorem takeBoth {x y : Bool} (h : (x && y)=true) : x=true ∧ y=true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | contradiction

private theorem split {x y : Bool} (h : (x || y)=true) : x=true ∨ y=true := by
  cases x <;> cases y <;> first | exact .inl rfl | exact .inr rfl | contradiction

private theorem firstRule {x y : Bool} (hx : x=true) : ((true && x) || y)=true := by
  cases hx
  rfl

private theorem secondRule {x y : Bool} (hy : y=true) : (x || ((true && y) || false))=true := by
  cases x <;> cases hy <;> rfl

private theorem one {x : Bool} (h : (x || false)=true) : x=true := by
  cases x <;> first | rfl | contradiction

private theorem twoRules {x y : Bool} (h : (x || (y || false))=true) : x=true ∨ y=true :=
  (split h).elim Or.inl (fun k => .inr (one k))

variable {b : Nat → Bool}

/-- From either dimension exclusion one of the two unit tests must hold.
The second exclusion also forces trace balance. -/
theorem fromNotOne (hf : Fixed b) (h : b notOne=true) :
    (b movedUnit=true ∨ b unit=true) ∧ b balancedTrace=true := by
  have e : ((b movedUnit && (b balancedTrace && true)) ||
    ((b unit && (b balancedTrace && (b trivialNull && true))) || false))=true :=
    (hf notOne).trans h
  cases twoRules e with
  | inl p => exact ⟨.inl (takeBoth p).1,(takeBoth (takeBoth p).2).1⟩
  | inr p => exact ⟨.inr (takeBoth p).1,(takeBoth (takeBoth p).2).1⟩

theorem fromJoint (hf : Fixed b) (hj : b joint=true) : b movedUnit=true := by
  have hu : b unit=true := (hf unit).symm.trans (secondRule (pair hj rfl))
  have ht : b balancedTrace=true := (hf balancedTrace).symm.trans (secondRule (pair hj rfl))
  have ha : b admits=true := (hf admits).symm.trans (secondRule (pair hj rfl))
  have hn : b trivialNull=true := (hf trivialNull).symm.trans (secondRule (pair ha rfl))
  have hz : b nonempty=true := (hf nonempty).symm.trans (secondRule (pair hu rfl))
  have ho : b notOne=true := (hf notOne).symm.trans
    (secondRule (pair hu (pair ht (pair hn rfl))))
  have hl : b bounded=true := (hf bounded).symm.trans (firstRule (pair hn (pair ht rfl)))
  have hd : b two=true := (hf two).symm.trans
    (firstRule (pair hz (pair ho (pair hl rfl))))
  have hi : b isometric=true := (hf isometric).symm.trans (secondRule (pair ha (pair hd rfl)))
  exact (hf movedUnit).symm.trans (secondRule (pair hu (pair hi rfl)))

#print axioms fromJoint
#print axioms fromNotOne
end Concise.NativeConstructiveSelection
