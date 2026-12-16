# Constructive register and trace-fragment syntax — private checkpoint

This future-only package changes no canonical source, original source, cache,
ledger, or current checkpoint status. It uses the existing complete `ATerm` and
`NFormula` datatypes. Their imports still transitively include Mathlib and the
geometric development; empty axiom closures of particular declarations do not
make those imports disappear or eliminate Lean/Nat foundations.

`ScopeCore.lean` represents term occurrences by duplicate-preserving `List Nat`.
Formula conjunction/disjunction concatenate occurrences, negation retains them,
and `existsReg i` removes **all** occurrences of i. Boolean membership and
closedness are executable. Direct membership, binder-removal, and closedness
lemmas are proved without Finset. There is no bounded-index approximation.

The executable `traceSupported` retains the exact original pattern order:
equality; conjunction; disjunction; unbounded existential; negated equality;
expanded bounded row; expanded negated less-than; and rejection of every other
shape. Both children of disjunction must belong to the fragment. The literal
`1`, reference/binder equalities, `k ≠ i`, and absence of both bound indices are
retained. Rows remain arbitrary recursively recognized formulas, including
unbounded existential formulas. No semantic truth or proof-check acceptance
is tested by the recognizer.

`ScopeLegacyBridge.lean` proves, for every term/formula/index, list membership
iff inherited Finset membership, exact Boolean membership correspondence,
closedness iff the inherited Finset is empty, exact Boolean recognizer equality,
and recognition iff the inherited `TraceSupported` proposition. The Boolean
equality covers rejection as well as acceptance; no closedness, generated-code,
truth, binder-freshness, or supportedness premise restricts its quantified input.
These are explicit legacy interfaces, so their statements retain old Finset
implementation dependencies. They are not empty-axiom completeness theorems.

The first checked implementation had the same source patterns but the default
Lean sparse-case elaborator introduced `traceSupported._sparseCasesOn_* →
Nat.land → Nat.bitwise → ... → propext`. Its sources and failed diagnostic are
preserved under `sparse-first-pass/`. The final implementation locally sets
`backward.match.sparseCases false` for this definition, selecting ordinary
constructor splitting while retaining all source clauses and the universal
legacy equality. This is a compiler elaboration choice, not an added axiom,
assumption, proof erasure, or restriction of accepted syntax. The option and
branch are in pinned Lean `Lean/Meta/Match/Match.lean`, lines 65–72 and 535–548.

The executable core and its direct scope lemmas have independently checked
empty axiom closures, including module-owned generated constants. The separate
legacy interfaces have their exact measured sets recorded in the owned audit.
The audit walks every type/body dependency, compares its memo collector with
Lean's built-in `collectAxioms` for every owned declaration, and forbids old
scope/recognizer/model references from the core. All owned declarations exclude
old completeness, old proof inference/checking/decoding, and `number_boundedAt`.
Audit-only imports make these banned references available to the environment;
they do not change the mathematical module imports or weaken the route test.

The finite runtime corpus is regression evidence, not the universal proof. It
includes duplicate occurrences, nested/shadowing binders, all constructors,
correct and incorrect capture guards, incorrect literal/reference shapes,
negative/rejected syntax, and bounded rows containing unbounded existentials.

Potential integration would place the core below a constructive completeness
statement formulated with this Boolean scope data. Compatibility with old
Finset statements should remain an explicit interface. This package proves
neither that new completeness theorem nor elimination of the separate classical
`number_boundedAt` double-negation step for arbitrary rows. Replacing syntactic
scope data alone does not discharge that semantic obligation, does not produce
a total proof-search program, and does not internally certify the whole geometry.
