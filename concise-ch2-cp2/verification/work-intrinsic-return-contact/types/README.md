# Polynomial search and finite growth

[New proof construction](Polynomial.lean) · [Contact and chart proofs](Contact.lean) · [Historical type comparisons](Bridge.lean) · [Support repairs](Repairs.lean) · [Evidence](types-audit.json)

## Actual proofs beyond the previous grammar

The five unrestricted signatures remain open. A larger class has positive solutions. For all natural \(m,r\), [squareTest](Polynomial.lean#L440) proves that the original syntax for

\[
  \forall j \le m,\quad \exists x,\quad x^2=(j+r)^2
\]

is closed and true and lies **outside** the earlier `scFin_Wide` grammar. [squareOutput](Polynomial.lean#L461) constructs the least accepted code and its decoded proof for every member of this family, with no truth, search or geometric premise. The type uses the historical proof checker. The proof term guarantees existence without promising a practical runtime for enumerating proof codes.

More generally, independently of the example, [polynomialSearch](Polynomial.lean#L190) decides an unbounded existential over conjunctions and disjunctions of polynomial equalities, disequalities and non-strict inequalities. Both sides may depend on the unknown. Other registers are arbitrary parameters. There is no degree bound. The cutoff is one plus the [weight](Polynomial.lean#L162) of the displayed terms with the unknown set to one. At an integer base above the sum of the coefficients, each coefficient is a digit. [sameOrder](Polynomial.lean#L99) proves by induction on Horner form that the comparison stays fixed beyond the cutoff. Search includes the cutoff itself.

[Testable](Polynomial.lean#L322) collects rows that can be decided at any assignment and support proof construction. This includes [previous finite rows](Polynomial.lean#L325) and [unguarded polynomial searches](Polynomial.lean#L331). The class is closed under conjunctions, disjunctions and repeated [bounded universal](Polynomial.lean#L353) and [guarded existential](Polynomial.lean#L384) quantifiers. In the original semantics, a bounded universal gives only double-negated truth of each instance. These closure proofs supply the missing decision independently for each child.

The auxiliary `Ready.bounded` constructor explicitly requires local stability. The concrete closure theorems derive it. [readyDerivation](Polynomial.lean#L259) produces a proof at the unchanged formula, including under additional outer positive existentials. On a returning chart [readyContact](Polynomial.lean#L426) gives an actual representing point and Cauchy partner for every closed true input in this class.

## What remains for the five unrestricted signatures

A numerical test with one free register is sparse when at most one integer satisfies it. For a returning chart [passed](Polynomial.lean#L467) asks whether some point at a finite stage of the original growth process lies strictly above every satisfying numeral. It makes sense for an empty test and contains no proof checker. [passedIff](Polynomial.lean#L471) proves equivalence to a numerical bound using growth past each mark in one direction and the stage maximum in the other.

[polynomialPassed](Polynomial.lean#L499) proves the common stage exists for **every sparse algebraic test**, including empty ones. The remaining [stageResidual](Polynomial.lean#L560) asks for a common stage only for sparse, non-algebraic finite tests with no other free registers and whose total failure is impossible. The tests may contain bounded quantifiers. [residualExact](Polynomial.lean#L565) and [residualChart](Polynomial.lean#L575) identify this condition with the historical completion and chart representation statements on any returning chart. A common stage permits finite enumeration, so a failure at every tested integer would imply total failure. Conversely, an actual witness bounds all witnesses by sparsity.

This identifies a missing uniform growth bound for each such row. Growth past each individual numeral alone does not furnish it. The [historical equivalences](Bridge.lean#L39) transfer the result to all five signatures. No unconditional solution to those five has been credited.

## One rational Cauchy row per search

Given a Boolean stream \(b\), the [sample](Contact.lean#L38) at time \(k\) is zero until the first true value at index \(n\). From then on it is \(1/(n+1)\). Each sample only requires a bounded prefix. The [Cauchy proof](Contact.lean#L47) uses the denominator of a positive rational tolerance as a cutoff. It never decides whether the stream will eventually succeed.

On the real axis the [compact zero equation](Contact.lean#L69) is \(1+a y\approx 0\), with \(\approx\) the original equivalence of rational Cauchy sequences. Lean proves three facts.

* A row [vanishes exactly when no index succeeds](Contact.lean#L95).
* A partner [exists exactly when some index succeeds](Contact.lean#L89). Every partner is [equivalent to the negative reciprocal](Contact.lean#L165) of the amplitude at the **first** successful index. The normalized partner is the constant \(-(1/(n+1))^{-1}\).
* For the actual proof-code checker [an arbitrary partner yields the least accepted code and its decoded proof](Contact.lean#L188). A true, closed, supported input supplies [nonvanishing](Contact.lean#L113). The [guarded subclass](Contact.lean#L201) supplies an actual partner.

## What an actual chart must represent

The [axial incidence pattern](Contact.lean#L321) uses recovered numerals and additive opposites. Mark a point \(y\) precisely when it is the opposite of a numeral \(n+1\) and the Cauchy row has compact contact with the corresponding negative reciprocal. Representation asks for a single square-valued scalar \(a\) in the chart such that \(Q(y,a)\) agrees with this pattern at **every** axial \(y\).

On any returning chart, [positive acceptance constructs the representing point](Contact.lean#L327) by taking the chart inverse of the numeral \(n+1\). With no acceptance the origin represents the pattern. Conversely, the chart can distinguish its origin from a live axial point and construct a contact for each live square value. Thus [representation is exactly the disjunction of no success and positive success](Contact.lean#L344). The representing point [is unique](Contact.lean#L400).

With a true, closed, supported input the representation problem [cannot have no solution](Contact.lean#L413), and [a positive solution gives canonical proof data](Contact.lean#L390). The general existence step remains open. This construction represents the contact pattern on the axis. It does not identify arbitrary elements of the chart with real numbers or prove completeness of the analytic geometry.

## Logical strength and historical scope

The [five exact historical propositions](Bridge.lean#L39) are each equivalent to the same fixed-point extraction principle for the checker. Lean now identifies that principle with [positive contact on nonvanishing checker rows](Contact.lean#L121), equivalently [representation of just those rows within any given returning chart](Contact.lean#L379). Neither implication assumes that the chart already represents all such patterns.

Two stronger statements have familiar logical strength.

* On [all fast rational Cauchy rows](Contact.lean#L258) with \(|a_k-a_n|<1/(n+1)\) for \(k\ge n\), obtaining a compact partner from nonvanishing is equivalent to binary Markov's principle. A single strict estimate \(1/(n+1)<|a_n|\) [already constructs a partner](Contact.lean#L229).
* [Representing every Boolean stream](Contact.lean#L385), whether vanishing or not, is equivalent to the limited principle of omniscience, expressed as no successful index or a successful index.

These stronger principles are not claimed for the restricted checker streams. The five unresolved targets consist of three among the 2,271 historical types with prior dependencies, plus two direct proof-search statements. The comparison still recovers [21 exact historical types](Repairs.lean), with 19 uses of choice eliminated. Their declarations still reach quotient soundness and propositional extensionality. No original unresolved statement earns unconditional credit.

## Verification

The contact replay starts in an empty Lean kernel environment at trust level zero. It checks 5,412 declarations, including 3,281 proofs, without importing modules. The 84 listed declarations across the two contact modules, 60 theorems, 21 definitions and three inductive families, have empty axiom lists. Their dependency closure contains no quotient primitives. This separate comparison includes selected declarations from Mathlib and Drk and uses the earlier repairs to rational arithmetic and Cauchy sequences.

The larger historical comparison explicitly adds `Quot.sound` and `propext` after checking the contact results. It verifies 9,778 declarations including 6,053 theorems. Each target and bridge is checked at its original type and universe levels. All five open targets are checked as signatures only, with their original proofs excluded. A corrupted proof is rejected for every new contact theorem, historical target and bridge. Proof recording checks cover all 6,053 theorems in the historical comparison and thus share its dependencies.

Run `python3 -B replay.py` here to verify the pinned [parent archive](../ReturnExt.zip), reconstructed input hash and saved report offline. To repeat the kernel checks on the original installation with Lean 4.29.1 and the compiled historical workspace, run

```sh
ulimit -s 65520
python3 -B replay.py --replay
```

The checker inserts the source fragments into the archived comparison, so they need no separate imports or build steps.

