# What detecting a changed name costs

[Exact reduction](Boundary.lean#L268) · [Involution test](Boundary.lean#L237) · [Higher universes](Boundary.lean#L199) · [Lean source](legacy-input.txt) · [Audit](legacy-audit.json) · [Replay](legacy-replay.log)

**The conjunction of the 172 historical statements and the higher-universe schemes passed a separate standard Lean check.** Its proof uses exactly `propext`, `Quot.sound` and `Classical.choice`. A contradiction in that conjunction would also be a contradiction in Lean with those principles. This is a relative result. No unconditional proof of consistency or new axiom-free historical credit is claimed.

## The test

Start with any ternary comparison table \(K\) on a type \(X\) with a chosen point. Give each point its old name and additional names from any type \(A\). The expanded carrier is \(X\times\mathrm{Option}(A)\), and comparisons read just the original points.

[The test](Boundary.lean#L210) asks whether every comparison-preserving involution that fixes all old names and differs from the identity as a function must move some individual name. The involution equation itself is pointwise. The quantifier over all extra name types is essential to the proof.

[Lean proves](Boundary.lean#L237) that this test is equivalent to double negation elimination for propositions together with dependent function extensionality at the universe of the extra names. The equivalence holds over every inhabited comparison table.

* [Double negation elimination](Boundary.lean#L10) follows by flipping a Boolean paired with a proof of the proposition under investigation. Under double negation the flip cannot equal the identity. A moved input supplies a proof.
* [Function extensionality](Boundary.lean#L24) follows because an endomorphism fixing every point is itself a pointwise involution. Point detection forces it to equal the identity, which gives uniqueness of inverse functions and then equality of pointwise equal dependent sections.
* [An explicit counterexample](Boundary.lean#L287) shows the observational limit. Exchanging two new Boolean names at each point fixes the old names and changes a specified name. Every comparison stays literally unchanged, even if just one argument moves. The test concerns names. Comparison data alone cannot distinguish the two new names in this construction.

## The remaining obligations

The [archive](Boundary.lean#L83) comprises 153 simplification statements, two searches, eight other earlier conclusions and the nine repaired statements at the small instances. The exact equivalence is

\[
\mathrm{archive}\;\longleftrightarrow\;
\mathrm{nameTest}(K)\land\mathrm{literalTests}.
\]

[The literal tests](Boundary.lean#L250) retain the unresolved equality conditions explicitly. This equivalence uses no propositional extensionality. It identifies where classical logical strength and function extensionality enter, without inferring either from the original table or from a single concrete symmetry.

[With propositional extensionality as a premise](Boundary.lean#L241), the name test alone is equivalent to the archive together with the diagonal universe instance. This instance includes all 153 simplification statements and nine repairs with data in \(\mathrm{Type}\ u\) and function arguments and results in \(\mathrm{Sort}\ (u+1)\). [The general construction](Boundary.lean#L199) also allows independent domain and codomain sort levels \(v,w\), including proof sorts, using the involution test at \(\max(u,v,w)\). The 119 arithmetic probes and 34 complementary probes cover all 153 names. The two searches and eight other conclusions retain their original instances.

## Two checks

Run `python3 -B check_legacy.py` here for offline verification against [the pinned previous archive](../ReturnDiagonal.zip). It reconstructs the input, checks the saved inventories and verifies the source digest and axiom list of the separate comparison. For a fresh verification on the original installation with the compiled historical workspace, run `ulimit -s 65520` followed by `python3 -B replay_legacy.py`.

The empty-environment replay at trust level zero checked 7,613 declarations including 4,637 submitted proofs. All 30 new declarations have empty axiom lists. It rejected a corrupted proof for each of the 23 new theorem roots. The full historical comparison reaches selected Mathlib and Drk declarations, quotient primitives and opaque constants. The point-detection equivalence, both reductions to the two logical principles and the Boolean counterexample avoid quotient and opaque declarations.

Only after that replay does [the comparison script](replay_legacy.py) append `standardComparison` in the ordinary imported environment. Its three dependencies are recorded separately in the audit under `comparison`. The theorem and its axioms are excluded from the independent replay and membership tally.
