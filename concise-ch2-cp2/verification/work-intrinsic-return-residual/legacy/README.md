# Seven historical helpers and the remaining conditions

[Main equivalence](Boundary.lean#L395) · [Lean supplement](Boundary.lean) · [Combined source](legacy-input.txt) · [Audit](legacy-audit.json) · [Log](legacy-replay.log)

Let \(H\) be the conjunction of the 153 historical simplification statements, two search statements and eight other archived conclusions at their original universe instances. Let \(D(a)\) denote the proposition \(a=a\) and \(T=D(\mathrm{true})\). Equality between propositions here is literal Lean equality. A logical equivalence alone cannot replace one of those equations.

Lean proves

\[
 H \quad\Longleftrightarrow\quad
 \text{seven}\ \land\ \text{remaining}.
\]

The [seven original tests](Boundary.lean#L386) are 1, 36, 42, 45, 47, 49 and 54. They concern the numeral inequality, constant universal quantification, negation of disjunction, membership of the empty list, dependent function equality, membership of a list with one new head and associativity of conjunction.

The [remaining conditions](Boundary.lean#L389) include double negation elimination for propositions, the two scalar anchor equations, the constant-predicate rule on proofs, empty sections, two tests on exceptional lists, the five Boolean equations, tests on runs of one letter, two tree conditions, the empty-list self-equality law, the absorbing-zero law and the natural-number law. These are still obligations. The proof neither assumes nor establishes the earlier \(\texttt{commonValue}\) principle that every element of every small type satisfies \(D(a)=T\). Minimality and independence remain open. No historical statement is newly counted as proved without hypotheses.

## The universal test on lists

For statement 48 the two sides are the Boolean computation \(\mathrm{all}(L,f)=\mathrm{true}\) and the proposition \(\forall a,\ a\in L\to f(a)=\mathrm{true}\). Call a proposition ordinary if it is literally \(T\) or \(\mathrm{False}\).

* [Universal closure](Boundary.lean#L3) uses only 1, 36, 47, double negation elimination and the empty-section law. If all the individual propositions are ordinary, their universal quantification is ordinary. For a failed universal the proof constructs two unequal functions without choosing a family of Boolean representatives.
* [The Boolean table](Boundary.lean#L40) follows from the original helpers without uniform self-equality. A singleton of the type of Boolean functions on the empty type supplies both implication equations with antecedent \(T\). Every member of that function type has the same literal self-comparison by the empty-list test.
* A [list is exceptional](Boundary.lean#L61) if some listed \(a\) has an implication \(a\in L\to f(a)=\mathrm{true}\) that is neither literally \(T\) nor literally false. [Every such case](Boundary.lean#L190) supplies a listed element with \(D(a)\ne T\), even if the list has repetitions or the other elements belong to an unrestricted type. [Section closure](Boundary.lean#L198) propagates the ordinary label through small dependent functions.
* Only two tests on exceptional lists remain. For the constant true predicate, require the universal to equal \(T\). For a predicate with a listed counterexample, require it to equal false. [Successful predicates reduce to constant true](Boundary.lean#L96). [Reconstruction](Boundary.lean#L135) covers the other cases using universal closure. Its proof does not invoke the earlier six-helper hypothesis or the converse that extracts the table.

## Repeated elements and tree labels

[The append equivalence](Boundary.lean#L326) exchanges 40 and 46 for the head-membership rule 49 and tests on repetitions of a single queried element. [Compression](Boundary.lean#L289) constructs one representative run for an arbitrary prefix and proves that it works for every subsequent tail with a run representative. The argument uses double negation elimination for a finite sequence of equality case splits within a proof.

[The certificate identity](Boundary.lean#L219) reduces all tree diagonal and false-absorption conditions for Boolean masks to \(D(e)=T\) for every certificate expression \(e\). A mask is a function from three positions to Booleans. Its self-comparison is fixed by function equality and the Boolean anchors.

[For the projective construction tree](Boundary.lean#L360), the test is that every tree's self-comparison equals the conjunction of its leaves' self-comparisons with the same parenthesization. False-absorption is required only at the six initial labels. Associativity propagates it through every join and meet. This equivalence uses only statement 54 and needs no double negation elimination.

## Verification

Run `python3 -B check_legacy.py` in this directory for the offline check. The verifier reconstructs the input from the [pinned parent archive](../ReturnContact.zip) and the Lean supplement. On the original installation run `ulimit -s 65520` followed by `python3 -B replay_legacy.py` for a fresh comparison. It needs the historical compiled workspace.

The 32 new declarations include 24 theorem roots. All 32 have empty axiom lists. The kernel replay began in an empty environment with trust level zero and checked 7,462 declarations including 4,555 submitted proofs. It rejected a corrupted proof for each new theorem. All 163 target types and universe levels were checked with the pinned support repairs. The combined historical comparison includes selected Mathlib and Drk declarations, quotient primitives and opaque constants. The 11 separately audited reductions outside the two full equivalences reach no quotient or opaque declarations.
