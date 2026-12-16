# Literal equality on finite lists

[Main equivalence](Boundary.lean#L252) · [Lean supplement](Boundary.lean) · [Combined input](legacy-input.txt) · [Audit](legacy-audit.json) · [Replay](legacy-replay.log)

The failed-list test now needs to be checked only if some listed implication cannot be written as **any equality on any small type**. The previous reduction tested a surviving failure whenever some such implication differed from the two ordinary truth labels. The new proof lets every member use a different witness type and a different equality.

Here \(D(a)\) means the Lean proposition \(a=a\), and \(T=D(\mathrm{true})\). All comparisons of propositions use literal equality. Logical equivalence alone does not suffice.

## Why finite support helps

[The finite equality theorem](Boundary.lean#L291) works for an arbitrary predicate \(P\) on a small type \(A\). Suppose that for each member of a finite list, \(P(a)\) is an equality on some small type, and that off the list \(P(a)=T\). Then \(\forall a, P(a)\) is itself literally an equality on a small type. If the universal statement fails, [its literal value is false](Boundary.lean#L196). These proofs use historical tests 1, 36, 47 and double negation elimination. They do not use the historical list conclusion or assume a choice function.

1. [Normalization](Boundary.lean#L273) reduces an individual equality to false or a self-comparison.
2. [Finite assembly](Boundary.lean#L162) collects the separate witnesses by induction on the list. At a new entry \(b\), the proof builds a section taking a decision on \(a=b\) as an input. The two branches give the desired self-comparisons. Double negation elimination justifies a case split inside a proof. It supplies no global decision procedure.
3. [The representation](Boundary.lean#L73) writes the universal as an equality of two functions. Each function takes a local decision as an input. At an affirmative entry both read the same witness. At a negative entry they read distinct bits. This part needs no double negation elimination once one section supplies all the diagonal labels.

[The list equivalence](Boundary.lean#L224) applies this to \(P(a)=(a\in L\to f(a)=\mathrm{true})\). The previous thinning and relevance restrictions still apply. The successful-list test remains open, as do failures with a listed implication outside the equality fragment. No example of such an implication or proof that this restriction is strict is claimed.

## What the reduction assumes

Let \(H\) be the conjunction of the 153 historical simplification statements, two search statements and eight other archived conclusions, at the original universe instances. Lean proves \(H\leftrightarrow(\mathrm{five}\land\mathrm{language})\). [Five](Boundary.lean#L242) original helpers occur directly, numbered 36, 42, 45, 49 and 54. The [other conditions](Boundary.lean#L245) include three [equivalent replacement tests](Boundary.lean#L115) for helpers 1, 47 and double negation elimination in the presence of helper 36.

* Two unequal constant functions on the lift of a proposition must give an input and a literal false comparison of the constants. This [forces helper 1](Boundary.lean#L8) on the lift of true and [forces double negation elimination](Boundary.lean#L15) by considering the constant bits.
* For pointwise equal dependent functions, function equality must literally equal the universal pointwise comparison.
* When one section supplies the diagonal labels of a family whose other labels are false, a mix of a success and a failure must give literal false for the universal comparison.

The five-helper count excludes these replacement tests. The number of independent assumptions remains unknown. The two anchors, proof-argument rule, empty sections, remaining list and Boolean tests, tree tests, empty-list diagonal test, absorbing-zero test and natural-number tests also remain obligations. None of the 163 historical conclusions is newly unconditional.

## Verification

Run `python3 -B check_legacy.py` in this directory for offline verification. It reconstructs the checked input from the [pinned previous archive](../ReturnFocus.zip) and this supplement. Run `ulimit -s 65520` followed by `python3 -B replay_legacy.py` for fresh verification on the original installation with the compiled historical workspace.

All 31 new declarations have empty axiom lists. The empty-environment replay at trust level zero checked 7,517 declarations, including 4,584 submitted proofs. It rejected a corrupted proof for each of the 18 new theorems. The full historical comparison includes selected Mathlib and Drk declarations, quotient primitives and opaque constants. All 17 separately audited theorems outside the main equivalence avoid quotient and opaque declarations.
