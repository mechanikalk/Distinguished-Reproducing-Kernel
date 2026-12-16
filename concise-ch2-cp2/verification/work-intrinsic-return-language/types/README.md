# Common contacts on the two constructed charts

[Open condition](Language.lean#L30) · [Countable complex chart](Language.lean#L386) · [Real chart](Language.lean#L395) · [Five historical types](Bridge.lean#L39) · [Evidence](types-audit.json)

The five historical statements reduce to the following **one question on a fixed, constructed table**. Choose either the countable complex chart or its real counterpart. No field premise, script law or fixed-state assumption occurs in the equivalence.

For the table's incidence relation \(Q\), take an [axial region](Residual.lean#L290) \(P\). For each mark \(x\) in this region, consider the hyperplane \(H_x=\{z:Q(x,z)\}\). Write \(P^\perp\) for the intersection of all these hyperplanes. Suppose each pair intersects, including repeated indices. If \(P^\perp\) is proper, **must it contain a point**? Here proper means that assuming every \(z\) belongs leads to contradiction. The common point may be anywhere in the chart.

[Lean proves the equivalence for both tables](Language.lean#L403). On either chart an affirmative answer recovers [proof selection](Language.lean#L408) for the original supported formulas. This criterion alone therefore does not distinguish the real and complex charts.

## What is proved about these intersections

* The marks lie on one axis. By [incidence alone](Language.lean#L70), the pairwise test says at most one mark is selected and the origin is excluded. It does not produce a selected mark. The origin case for the original selection problem is already decidable.
* [Every finite batch](Language.lean#L129) has a common point, and assuming the total intersection has no point [leads to contradiction](Language.lean#L137). These arguments work on ordinary returning charts.
* [Double polarity](Language.lean#L91) recovers the region on every mark. A mark incident with every point in the polar belongs to the region. This holds even before a point of the polar is found.
* On the two constructed charts [membership in a proper polar is decidable at each probe](Language.lean#L184). The column either misses the axis or contacts it at just one point. The least radial state recognizes marks at its axial points, and on these models that state contains every point.

The remaining problem is to exhibit one point of the whole intersection. Pointwise decisions and double-negated existence have not supplied it.

## Which earlier suppliers can be combined

[Script reproduction](Language.lean#L221) already gives a common point on any chart satisfying that law, even without properness. [Radial uniqueness](Language.lean#L210) gives agreement of fixed states everywhere. [Together on the same chart](Language.lean#L253) they construct a selector of actual proof data. The [first-step record of uniqueness](Language.lean#L273) also suffices alongside script reproduction.

The countable complex model has exactly this early record, and [the full script law is false there](Language.lean#L415). A general theorem about a script-reproducing chart and a theorem about uniqueness on this model do not jointly supply either missing result. Only the stated common-contact condition on the constructed chart remains necessary here.

## What extending the criterion would cost

For an arbitrary Boolean stream, use the successor of its first true index as the possible mark. [Such families always pass the pairwise test](Language.lean#L286). On a radially unique chart, asking for a common point of each **proper** polar of this kind is [equivalent to binary Markov's principle](Language.lean#L353). Dropping properness too is [equivalent to the limited principle of omniscience](Language.lean#L363). These equivalences concern arbitrary streams. They do not identify either stronger principle with the restricted geometric question above.

[Comparing two charts](Language.lean#L371) relates these unrestricted principles on a radially unique chart to radial uniqueness and its early record on a chart with script reproduction. The two charts may use different carriers. No existence of a chart combining both laws is inferred.

## Earlier reduction by radial positions

Take any [axial region](Residual.lean#L290) \(P\) selecting at most one mark. Suppose total failure is impossible. Under the existing script reproduction law, [Lean constructs](Focus.lean#L274) a **unique radial point** \(x\) for which
\[
 \neg\neg(\operatorname{Mark}(x)\land P(x)).
\]
Every actual selection lies at this point. The existence conclusion gives an \(x\) outside the double negation. Extracting a mark at \(x\) is still open.

For the construction, [compile the region](Focus.lean#L239) to a Boolean test over marks. Track the reciprocal \(1/(32(n+1))\) until the first positive bit and hold it constant thereafter. The factor 32 comes from the existing speed estimate for scripts. A hypothetical positive bit [identifies the endpoint](Focus.lean#L23) by the constant tail. Since total failure is impossible, the endpoint cannot be zero. [Invert it](Focus.lean#L60), divide by 32 and subtract the unit. [Descending from the flag construction](Focus.lean#L92) gives a radial point on the original chart that coincides with any positive index. No infinite sequence of arbitrarily chosen representatives is used.

## Exactly what the fixed states must supply

The radial update closes a comparison step under domination by its output labels. Its least nonempty fixed state is the union of the downward closures of the finite stages. Here the key mechanism is [decidability of mark membership](Focus.lean#L181) at every radial point of this least state. A stage label bounds all possible indices for the point, so finite axial equality tests suffice. Conversely, [every mark enters the least state](Focus.lean#L135) by the existing growth theorem.

For the point \(x\) above, [membership in every radial fixed state](Focus.lean#L230) is equivalent to \(\operatorname{Mark}(x)\land P(x)\). [Double-negated membership](Focus.lean#L235) holds already. The [remaining condition](Focus.lean#L287) asks whether any two radial fixed states agree at just these positions. The whole carrier and the least state are among the fixed states. Agreement on all points would suffice but isn't required here.

* On an ordinary returning chart, [the five historical statements are each equivalent to two requirements together](Focus.lean#L297). Each selection whose total failure is impossible has such a position, and all radial fixed states agree at these positions.
* The previously defined script reproduction law adds reports and agreement with the shared table to ordinary return. It [supplies the first requirement](Focus.lean#L274). [Agreement alone](Focus.lean#L318) is then equivalent to each of the five statements, via the [existing signature comparisons](Bridge.lean#L39) and [returned search](Focus.lean#L329). It is also [equivalent to the earlier recurrence condition](Focus.lean#L325).

Script reproduction is a separate case here. There is no derivation of it from ordinary return in this supplement, and no unconditional solution to any of the five historical signatures is credited.

## Earlier geometric reduction by recurrence


Consider a returning chart with relation \(Q\), origin \(o\), unit \(e\) and transverse point \(f\). Use the marks generated from the origin by successive unit steps. Build [regions](Residual.lean#L20) with the following operations.

* A coordinate or a constant mark is a drawing. Add and multiply drawings by the chart's incidence constructions.
* Test two drawings for coincident output, or compare their norms. Take intersections, unions and complements.
* Introduce an auxiliary point and project it out, allowing only marks up to the norm of a previous drawing.

An [axial region](Residual.lean#L290) starts with the moving point and the origin. Suppose it selects at most one mark and the assertion that it selects no mark leads to contradiction. Cut the selection off at any mark \(q\). A square-valued point records a selection if its contacts along the entire axis are precisely the additive opposites of successors of selected marks.

[Each cutoff has such a point](Residual.lean#L460), [uniquely](Residual.lean#L382), without any search premise. [Any two of these points](Residual.lean#L491) coincide or at least one is the origin. The remaining question is whether **one point occurs for arbitrarily large cutoffs**. This weak recurrence is [equivalent to a point recording the uncut selection](Residual.lean#L519). No sequence of chosen representatives, limit operation or convergence rate is assumed.

[The equivalence](Residual.lean#L549) identifies this recurrence law with each of the five historical completion statements on any returning chart. [The comparison](Residual.lean#L555) also recovers the earlier contact formulation. A proof from the chart alone remains open. The finite constructions and uniqueness arguments do not supply an unbounded recurrence witness.

## Why the criterion is exact

[The encoding](Residual.lean#L140) translates generated regions into finite tests using arithmetic registers. It reserves fresh labels for the projected coordinate and its bound. Complements use a constructively computed dual. [The converse translation](Residual.lean#L242) adds a geometric coordinate for each bounded quantifier, reusing all prior coordinates on the product. Universals use complementation and bounded projection. The comparison of drawing values follows from arithmetic and norm order already proved for marks.

[The selection theorem](Residual.lean#L339) uses stability of open supported formulas in one direction and the earlier compilation of first successful indices into sparse finite rows in the other. [Contact recovery](Residual.lean#L440) uses the inverse of the successor when there is a selected mark. The origin records an empty selection. Splitting a proposed square-valued point into origin or live cases recovers the corresponding alternative constructively.


## Actual proofs beyond the previous grammar

The five unrestricted signatures remain open. A larger class has positive solutions. For all natural \(m,r\), [squareTest](Polynomial.lean#L440) proves that the original syntax for

\[
  \forall j \le m,\quad \exists x,\quad x^2=(j+r)^2
\]

is closed and true and lies **outside** the earlier `scFin_Wide` grammar. [squareOutput](Polynomial.lean#L461) constructs the least accepted code and its decoded proof for every member of this family, with no truth, search or geometric premise. The type uses the historical proof checker. The proof term guarantees existence without promising a practical runtime for enumerating proof codes.

More generally, independently of the example, [polynomialSearch](Polynomial.lean#L190) decides an unbounded existential over conjunctions and disjunctions of polynomial equalities, disequalities and non-strict inequalities. Both sides may depend on the unknown. Other registers are arbitrary parameters. There is no degree bound. The cutoff is one plus the [weight](Polynomial.lean#L162) of the displayed terms with the unknown set to one. At an integer base above the sum of the coefficients, each coefficient is a digit. [sameOrder](Polynomial.lean#L99) proves by induction on Horner form that the comparison stays fixed beyond the cutoff. Search includes the cutoff itself.

[Testable](Polynomial.lean#L322) collects rows that can be decided at any assignment and support proof construction. This includes [previous finite rows](Polynomial.lean#L325) and [unguarded polynomial searches](Polynomial.lean#L331). The class is closed under conjunctions, disjunctions and repeated [bounded universal](Polynomial.lean#L353) and [guarded existential](Polynomial.lean#L384) quantifiers. In the original semantics, a bounded universal gives only double-negated truth of each instance. These closure proofs supply the missing decision independently for each child.

The auxiliary `Ready.bounded` constructor explicitly requires local stability. The concrete closure theorems derive it. [readyDerivation](Polynomial.lean#L259) produces a proof at the unchanged formula, including under additional outer positive existentials. On a returning chart [readyContact](Polynomial.lean#L426) gives an actual representing point and Cauchy partner for every closed true input in this class.

## Earlier formulation using finite growth

A numerical test with one free register is sparse when at most one integer satisfies it. For a returning chart [passed](Polynomial.lean#L467) asks whether some point at a finite stage of the original growth process lies strictly above every satisfying numeral. It makes sense for an empty test and contains no proof checker. [passedIff](Polynomial.lean#L471) proves equivalence to a numerical bound using growth past each mark in one direction and the stage maximum in the other.

[polynomialPassed](Polynomial.lean#L499) proves the common stage exists for **every sparse algebraic test**, including empty ones. The remaining [stageResidual](Polynomial.lean#L560) asks for a common stage only for sparse, non-algebraic finite tests with no other free registers and whose total failure is impossible. The tests may contain bounded quantifiers. [residualExact](Polynomial.lean#L565) and [residualChart](Polynomial.lean#L575) identify this condition with the historical completion and chart representation statements on any returning chart. A common stage permits finite enumeration, so a failure at every tested integer would imply total failure. Conversely, an actual witness bounds all witnesses by sparsity.

The geometric criterion above eliminates the numerical syntax from this remaining question. The numerical form identifies a missing uniform growth bound for each such row. Growth past each individual numeral alone does not furnish it. The [historical equivalences](Bridge.lean#L39) transfer the result to all five signatures. No unconditional solution to those five has been credited.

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

The report lists 57 transitive dependencies of `meets` under `polar_basis`, 64 of `sameFocus` under `focus_basis` and 61 of `recurrenceLaw` under `recurrence_basis`. Each count includes the definition itself and inductive constructors. They use only logic, products and the geometric constructions. No `Nat`, arithmetic formula syntax, Drk or Mathlib enters these three conditions. The proofs of equivalence connect these statements with the historical syntax. The new [Language.lean](Language.lean) contains 32 theorems and five definitions.

The contact replay starts in an empty Lean kernel environment at trust level zero. It checks 15,834 declarations, including 10,849 proofs, without importing modules. The 186 listed declarations across the five contact modules, 140 theorems, 41 definitions and five inductive families, have empty axiom lists. Their dependency closure contains no quotient primitives. This separate comparison includes selected declarations from Mathlib and Drk and uses the earlier repairs to rational arithmetic and Cauchy sequences.

The larger historical comparison explicitly adds `Quot.sound` and `propext` after checking the contact results. It verifies 18,309 declarations including 12,266 theorems. Each target and bridge is checked at its original type and universe levels. All five open targets are checked as signatures only, with their original proofs excluded. A corrupted proof is rejected for every new contact theorem, historical target and bridge. Proof recording checks cover all 12,266 theorems in the historical comparison and thus share its dependencies.

Run `python3 -B replay.py` here to verify the pinned [parent archive](../ReturnFocus.zip), reconstructed input hash and saved report offline. To repeat the kernel checks on the original installation with Lean 4.29.1 and the compiled historical workspace, run

```sh
ulimit -s 65520
python3 -B replay.py --replay
```

The checker inserts the source fragments into the archived comparison, so they need no separate imports or build steps.

