# Literal equality on finite sets of observations

[Standalone proofs](ReturnFiniteRules.lean) · [Historical comparison](Boundary.lean#L51) · [Historical names](prior/targets.json) · [Core replay](core-audit.json) · [Historical replay](legacy-replay.log)

The [main equivalence](Boundary.lean#L51) removes the need for a separate finite quantifier split in the historical logical comparison. This uses two instances of the original polymorphic statements in addition to the instances in the earlier small comparison. The enlarged conjunction is explicit on the left of the equivalence.

## Which tests suffice?

The argument uses the following historical tests on literal equality of Lean propositions.

* Helper 36 says \((\forall\_ : A, P) = P\) when \(A\) is inhabited. The argument uses both \(A : \mathrm{Prop}\) and \(A : \mathrm{Type}\).
* Helper 50 on a small type \(A\) inserts an observation at \(a\). Given predicates \(p,q\), it equates \(\forall x,\ (x=a \lor q(x)) \to p(x)\) with \(p(a) \land (\forall x,\ q(x)\to p(x))\).
* Only the empty list case of helper 48 is used as a premise. It equates \( \mathrm{true}=\mathrm{true} \) with the universal Boolean test on that list.

The reduced proof also uses a case split on propositions and function extensionality on proposition-valued maps. In the [historical comparison](Boundary.lean#L51), the earlier test for a changed name supplies both. The test asks whether a comparison-preserving involution on every enlargement of a pointed table by duplicate names must move an individual name when it differs from the identity function. This itself remains a hypothesis.

On a singleton the insertion rule gives \(P=P\land(Q\to P)\). On [two points](ReturnFiniteRules.lean#L41) the two orders of insertion give \((P\land Q)=(Q\land P)\). This makes every implication with a refuted antecedent [literally equal](ReturnFiniteRules.lean#L70) to \(\neg\mathrm{False}\). In particular, replacing an antecedent by a logically equivalent proposition preserves the literal implication. The proof for this last step splits on whether the antecedent holds.

The [finite list identity](ReturnFiniteRules.lean#L124) turns any universal over list membership into a right-associated conjunction with final value \(\neg\mathrm{False}\). An exhaustive list for \(\mathrm{Fin}(n)\) gives the [full quantifier split](ReturnFiniteRules.lean#L166). The same proof gives the full list test, associativity, De Morgan for disjunction and the insertion rule over proof domains. These conclusions are literal equalities.

## What remains conditional?

Let \(H\) be the earlier conjunction of 172 statements, including 153 simplification statements, nine other proposition equalities, two proof-search theorems and eight additional historical conclusions. It uses the universe instances in the [pinned earlier input](prior/legacy-input.txt). The new theorem states

\[
  (H \land t036^{(0)} \land t050^{(1)})
  \longleftrightarrow
  \mathrm{nameTest}(K)\land\mathrm{finiteRemainder}
\]

for every table \(K\) with a chosen point. The two extra instances are the proof domain for helper 36 and the data domain for helper 50. Both occur in the original universe-polymorphic goals. This argument does not derive those instances from \(H\) alone.

The [remaining list](Boundary.lean#L46) retains the input tests, literal empty and cons membership, a numeral test, conditions on diagonal labels and failures of function equality, two anchor equalities, repeated disjunctions, syntax trees and zero tests. The earlier failed-list exceptions, finite splitting conditions, arrow tests, natural number endpoints and separate negation and associativity tests are derived. The conditional equivalence earns **zero new unconditional historical proofs**. It supplies no general principle of propositional extensionality.

## Verification

The [standalone module](ReturnFiniteRules.lean) imports only Init. The checker builds it with warnings as errors, then submits all 24 theorem roots and their dependencies to a fresh empty Lean 4.29.1 kernel at trust level zero. It allows only local declarations and declarations from Init. It rejects axioms, quotients, opaque constants, unsafe and partial declarations. The kernel accepted 194 submitted declarations including 47 theorems, generated 13 more recursors and rejected 24 corrupted proofs. Hypotheses in these theorems remain explicit.

The separate historical comparison checked 172 exact signatures against the original environment and confirmed that their earlier proofs were absent. It replayed 7,614 declarations including 4,641 submitted theorems in a fresh empty kernel at trust level zero. The 27 theorem roots and four definitions have empty axiom lists. It rejected 27 corrupted proofs and repeated the previous membership checks for all 4,641 theorems. The comparison reaches selected Mathlib and Drk declarations, quotient primitives and opaque real helpers. Only the final comparison root reaches those dependencies. The [finite laws](Boundary.lean#L13) and [elimination of exceptional list tests](Boundary.lean#L33) use only Init and local declarations.

Run `python3 -B check.py` for the offline audit of saved evidence. To repeat the standalone proof check, use `python3 -B check_core.py` with the project toolchain. The script accepts an alternative path to Lean 4.29.1 in `LEAN_SYSROOT`. For a fresh historical comparison the original compiled workspace is also required. Run these commands in this directory.

```sh
ulimit -s 65520
python3 -B check_core.py
python3 -B replay.py
python3 -B check.py
```
