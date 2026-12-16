# How far do the historical tests reduce?

[Lean supplement](Boundary.lean) · [Combined source](legacy-input.txt) · [Replay evidence](legacy-audit.json)

Write H for the 153 simplification statements, two search statements and eight additional historical conclusions at the universe instances pinned in the earlier work. Write \(D(x)\) for \(x=x\) and \(T\) for \(D(\mathrm{true})\). Every equality between propositions in these tests is literal Lean equality. A logical equivalence alone would leave the historical requirement open.

## Exact criterion

[contactExact](Boundary.lean#L154) proves both directions of

\[
H \iff \text{eight} \land t_{48} \land \text{DNE} \land \text{diagonals}
        \land \text{anchors} \land \text{proofRule}.
\]

[The eight](Boundary.lean#L2) are 1, 36, 40, 42, 45, 46, 47 and 54. They cover the numeral inequality test, constant quantification, list membership under append, negation of disjunction, empty and singleton list membership, dependent function equality and conjunction associativity. Statement 48 is the list universal test. DNE is double negation elimination for propositions. The previous diagonal tests for trees, empty lists, absorbing zeros and natural numbers remain in force.

Two replacements for earlier assumptions explain the change.

* [The anchors](Boundary.lean#L128) are \(D(1_{\mathbb N})=T\) and \(D(\mathrm{false})=T\). Together with the other conditions they recover the whole certificate polarity rule, statement 34. [The proof](Boundary.lean#L85) gets the true disjunction from the absorbing-zero law applied at the number one, the negative test from the natural-number law, and the false implication from statement 48 on the empty list of units. Negation of disjunction then gives the Boolean conjunction test. Induction covers every certificate, in both polarities.
* [proofExact](Boundary.lean#L147) reduces statement 50 to the following law for every proposition \(A\), proof \(a:A\), and propositions \(P,Q\).

\[
(A \to ((a=a)\lor Q) \to P) = (P \land (A \to Q \to P)).
\]

At the historical universe instance the domain of the two predicates in statement 50 is a proposition. Proof irrelevance lets us evaluate each predicate at the given proof. This explains why that statement cannot directly supply insertion into arbitrary lists of small types. The displayed law still requires a proof.

## What the empty list forces

[vacantExact](Boundary.lean#L309) isolates the empty-list fragment of statement 48. Given only 36, 45, 47 and DNE, that fragment is equivalent to the following two requirements.

1. For each Boolean \(b\), \((\mathrm{False}\to b=\mathrm{true})=T\).
2. For each empty small type \(A\), the constant section \(f:A\to\mathrm{Bool}\) with value true satisfies \(D(f)=T\).

For inhabited domains, statement 36 already handles constant quantification. For empty domains, statement 47 identifies the remaining universal test with the self-equality of this section. No assumption about all self-equalities enters this result.

## Under uniform self-equality

The earlier condition commonValue says \(D(x)=T\) for every element of every small type. **This is an additional hypothesis.** Under it [uniformExact](Boundary.lean#L290) proves

\[
H \iff \text{eight} \land \text{DNE} \land \text{proofRule} \land \text{bitTable}.
\]

[bitTable](Boundary.lean#L169) has five entries. One is \((T\lor T)=T\). For \(b\) equal to false and true, the other four are

\[
(\mathrm{False}\to b=\mathrm{true})=T,\qquad
(T\to b=\mathrm{true})=(b=\mathrm{true}).
\]

[uniformTests](Boundary.lean#L280) proves that these entries recover statements 34 and 48 jointly, with a converse. The key step is [codedAll](Boundary.lean#L204). When every \(P(a)\) is literally \(T\) or false, form two sections at each \(a\), one constantly false and the other constantly true on the lifted type of proofs of \(\neg P(a)\). Equality of these sections holds exactly when \(P(a)\) does, using DNE. Uniform self-equality and the inequality test make this a literal equality of propositions. Statement 47 then turns the full universal statement into one equality of functions. This avoids choosing a Boolean classifier for an arbitrary family.

The reductions do not establish minimality or independence. Neither criterion supplies a proof of H from the bare datum. The historical ledger gains zero unconditional proofs.

## Verification

Run `python3 -B check_legacy.py` here for the offline check. On the original installation run `ulimit -s 65520` followed by `python3 -B replay_legacy.py` to rebuild and compare the evidence. The latter requires the historical compiled workspace. The supplement is inserted into the namespace from the pinned [parent archive](../ReturnExt.zip).

The [audit](legacy-audit.json) and [log](legacy-replay.log) cover 31 new declarations, including 23 theorems. The empty-environment replay checked 7,445 declarations at trust level zero, including 4,547 submitted proofs. Every root has an empty axiom list. The kernel rejected a corrupted proof for each new theorem. The historical replay compares all 163 original types and universe parameters, using the pinned support repair list. Its combined context includes selected Mathlib and Drk declarations, opaque constants and quotient primitives. The individual reductions tracked separately from the two full criteria reach neither opaque constants nor quotient primitives.
