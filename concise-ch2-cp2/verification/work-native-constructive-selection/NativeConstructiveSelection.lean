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

/-- A and B together force the moved unit and a balanced trace. -/
theorem forcePair (hf : Fixed b) (ha : distinctDimensions b=true)
    (hb : upperAlternative b=true) : b movedUnit=true ∧ b balancedTrace=true := by
  have ht : b balancedTrace=true := by
    unfold upperAlternative at hb
    cases split hb with
    | inl h => exact (fromNotOne hf h).2
    | inr h =>
      have e : ((b trivialNull && (b balancedTrace && true)) || false)=true :=
        (hf bounded).trans h
      exact (takeBoth (takeBoth (one e)).2).1
  have hm : b movedUnit=true ∨ b unit=true := by
    unfold distinctDimensions at ha
    cases split ha with
    | inl h =>
      have e : ((b movedUnit && true) || ((b unit && true) || false))=true :=
        (hf nonempty).trans h
      exact (twoRules e).elim (fun p => .inl (takeBoth p).1) (fun p => .inr (takeBoth p).1)
    | inr h => exact (fromNotOne hf h).1
  refine ⟨?_,ht⟩
  cases hm with
  | inl hw => exact hw
  | inr hu =>
    have e : ((b isometric && (b movedUnit && true)) || ((b joint && true) || false))=true :=
      (hf unit).trans hu
    cases twoRules e with
    | inl p => exact (takeBoth (takeBoth p).2).1
    | inr p => exact fromJoint hf (takeBoth p).1

private theorem specialize {x y : Bool} (h : (!x || y)=true) (hx : x=true) : y=true := by
  cases hx
  exact h

/-- The two balances produce incidence along the whole line.
Specialization at slope one then forces the mark and both pullback tests. -/
theorem forceInputs (hf : Fixed b) (hc : consistent b=true) :
    b matching=true ∧ b marked=true ∧ b repeats=true := by
  have h : ((distinctDimensions b && upperAlternative b) && specializes b)=true := hc
  have ab := takeBoth (takeBoth h).1
  have mt := forcePair hf ab.1 ab.2
  have hp : b balancedPair=true := (hf balancedPair).symm.trans (secondRule (pair mt.2 rfl))
  have hz : b couplingZero=true := (hf couplingZero).symm.trans (secondRule (pair hp rfl))
  have hl : b lineZero=true := (hf lineZero).symm.trans (firstRule (pair mt.1 (pair hz rfl)))
  have hs : (!b lineZero || b incident)=true := (takeBoth h).2
  have hi : b incident=true := specialize hs hl
  have ei : ((b matching && (b marked && true)) || false)=true := (hf incident).trans hi
  have em := takeBoth (one ei)
  have ec : ((b isometric && (b canonical && true)) || false)=true := (hf matching).trans em.1
  have he : b canonical=true := (takeBoth (takeBoth (one ec)).2).1
  have er : ((b matching && (b repeats && (b inverse && true))) || false)=true :=
    (hf canonical).trans he
  exact ⟨em.1,(takeBoth em.2).1,(takeBoth (takeBoth (one er)).2).1⟩

/-- The first 27 rules, in the same order as the stored stable proof.
The tail of the assignment is fixed to false by the same update. -/
theorem allClaims (hf : Fixed b) (h0 : b matching=true)
    (h1 : b marked=true) (h2 : b repeats=true) : ∀ i, b i=fullBits i := by
  have h3 : b incident=true := (hf incident).symm.trans (firstRule (pair h0 (pair h1 rfl)))
  have h4 : b splitMark=true := (hf splitMark).symm.trans (firstRule (pair h3 rfl))
  have h5 : b splitStar=true := (hf splitStar).symm.trans (firstRule (pair h4 rfl))
  have h6 : b movedUnit=true := (hf movedUnit).symm.trans (firstRule (pair h4 (pair h5 rfl)))
  have h7 : b couplingZero=true := (hf couplingZero).symm.trans (firstRule (pair h4 (pair h5 rfl)))
  have h8 : b positiveAnchor=true := (hf positiveAnchor).symm.trans (firstRule (pair h6 rfl))
  have h9 : b balancedPair=true := (hf balancedPair).symm.trans (firstRule (pair h7 (pair h8 rfl)))
  have h10 : b balancedTrace=true := (hf balancedTrace).symm.trans (firstRule (pair h9 rfl))
  have h11 : b nonempty=true := (hf nonempty).symm.trans (firstRule (pair h6 rfl))
  have h12 : b notOne=true := (hf notOne).symm.trans (firstRule (pair h6 (pair h10 rfl)))
  have h13 : b separatesZero=true := (hf separatesZero).symm.trans (firstRule (pair h0 rfl))
  have h14 : b trivialNull=true := (hf trivialNull).symm.trans (firstRule (pair h13 rfl))
  have h15 : b bounded=true := (hf bounded).symm.trans (firstRule (pair h14 (pair h10 rfl)))
  have h16 : b two=true := (hf two).symm.trans (firstRule (pair h11 (pair h12 (pair h15 rfl))))
  have h24 : b returnedDecoding=true := (hf returnedDecoding).symm.trans (firstRule (pair h0 rfl))
  have h25 : b lineZero=true := (hf lineZero).symm.trans (firstRule (pair h6 (pair h7 rfl)))
  have h26 : b varies=true := (hf varies).symm.trans (firstRule (pair h0 (pair h25 rfl)))
  have h17 : b preservesZero=true := (hf preservesZero).symm.trans (firstRule (pair h0 (pair h2 rfl)))
  have h18 : b isometric=true := (hf isometric).symm.trans (firstRule (pair h17 rfl))
  have h19 : b unit=true := (hf unit).symm.trans (firstRule (pair h18 (pair h6 rfl)))
  have h20 : b admits=true := (hf admits).symm.trans (firstRule (pair h18 rfl))
  have h21 : b square=true := (hf square).symm.trans (firstRule (pair h18 rfl))
  have h27 : b joint=true := (hf joint).symm.trans (firstRule (pair h19 (pair h10 (pair h20 rfl))))
  have h28 : b inverse=true := (hf inverse).symm.trans (firstRule (pair h21 rfl))
  have h22 : b canonical=true := (hf canonical).symm.trans (firstRule (pair h0 (pair h2 (pair h28 rfl))))
  have h23 : b decoding=true := (hf decoding).symm.trans (firstRule (pair h22 rfl))
  have h29 : b renders=true := (hf renders).symm.trans (firstRule (pair h23 rfl))
  intro i
  iterate 30
    cases i
    · assumption
    rename_i i
  exact (hf (i+30)).symm

theorem unique (hf : Fixed b) (hc : consistent b=true) : ∀ i, b i=fullBits i :=
  let h := forceInputs hf hc
  allClaims hf h.1 h.2.1 h.2.2

theorem exists_full : Fixed fullBits ∧ consistent fullBits=true := by
  refine ⟨?_,rfl⟩
  intro i
  iterate 30
    cases i
    · rfl
    rename_i i
  rfl

theorem selection :
    (Fixed fullBits ∧ consistent fullBits=true) ∧
    ∀ c, Fixed c → consistent c=true → ∀ i, c i=fullBits i :=
  ⟨exists_full,fun _ => unique⟩

#print axioms forceInputs
#print axioms allClaims
#print axioms selection
end Concise.NativeConstructiveSelection
