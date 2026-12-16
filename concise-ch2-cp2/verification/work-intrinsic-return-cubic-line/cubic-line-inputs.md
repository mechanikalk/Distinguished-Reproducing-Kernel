# Reading a value during a history

The [observation](ReturnCubicLineRange.lean#L47) uses a table K and a sequence S of states. Both inputs and the result must occur in the same state.

The [history tests](ReturnCubicLineHistory.lean#L46) are a conjunction of proved properties of each of the two examples. Membership of a scalar in a state and the existence of a comparison giving that scalar are separate statements.

The printed types and bodies below come from [the dependency audit](cubic-line-audit.json).

## cu_read

`ReturnCubicLineRange` · definition

```lean
{X : Type} → (X → X → X → Prop) → (Nat → X → Prop) → X → Prop
fun {X} K S d => ∃ n x y, S n x ∧ S n y ∧ S n d ∧ K x y d
```

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `Nat` · inductive in `Init.Prelude`
* `Nat.succ` · constructor in `Init.Prelude`
* `Nat.zero` · constructor in `Init.Prelude`
