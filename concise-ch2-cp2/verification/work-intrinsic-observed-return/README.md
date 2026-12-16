# What the two adjoint signs determine

[Operator pair](ObservedOperators.lean#L44) · [Four comparisons](ObservedFour.lean#L75) · [Symmetry criterion](ObservedSymmetry.lean#L102) · [Closed example](ObservedEntry.lean#L63) · [Statement inventory](observed-inventory.md) · [Expanded conditions](observed-basis.md)

## One comparison table, two forms

Use homogeneous coordinates \((t,x)\), with \(x\) a pair of recovered scalar codes. Write \(h(x,y)=x_1 y_1^*+x_2 y_2^*\). The positive form is \(P=ts^*+h(x,y)\) and the indefinite form is \(N=ts^*-h(x,y)\). The adjoint of an operator depends on this choice.

| Recovered generator | Positive form \(P\), CP² | Indefinite form \(N\), CH² |
|---|---|---|
| Hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_w(t,x)=(-h(x,w),tw)\) | Skew-adjoint | Self-adjoint |

The signs distinguish the generators on either common form. Each generator is skew-adjoint for the form of its own geometry. [The paired result](ObservedOperators.lean#L44) obtains a second mark, a copy in a distinct row and a phase \(i\) from the same return tests. In the two orders of one comparison the outputs represent \(i\) and \(-i\), with \(i^*=-i\) and \(i^2=-1\). The partner direction is \(w=iv\). For all ordered pairs of spatial directions the product laws give

\[
 C_{iv} B_u=B_v C_{iu},\qquad C_{iv} C_{iu}=-B_v B_u .
\]

For \(u=v\) this gives opposite squares. The proof exhibits a nonzero direction \((1,0)\) and rules out the wrong sign on each generator's own form for every nonzero direction. The spatial dimension here belongs to the recovered chart. These are algebraic statements about the codes, with equality given by their readings.

## How much of the second form is needed?

[The four-comparison theorem](ObservedFour.lean#L75) starts with an ordinary returned frame. Take any relation \(D\) on triples with a chosen image for each of the three coordinate vectors \(T,U,V\). It may be partial or have several images. Fix either sign \(\epsilon\) and write \(a\) for any proposed image of \(x\) and \(b_y\) for the chosen image of \(y\).

* Check \(P(a,y)=\epsilon P(x,b_y)\) against \(y=T,U,V\) for every proposed pair \((x,a)\).
* Check \(N(b_x,y)=-\epsilon N(x,b_y)\) only for \((T,T),(U,U),(U,V),(V,V)\).

Those conditions are equivalent to agreement with the corresponding generator on every supplied pair and both adjoint identities on all pairs of the relation. The direction is the spatial part of \(b_T\). No linearity or choice of images away from the three vectors is needed. This is a sufficiency result for four readings of \(N\) together with the indicated readings of \(P\). Minimality is open.

The two signs force the time component of \(b_T\) to vanish. They also kill three entries of the spatial block. [The reverse off-diagonal entry](ObservedFour.lean#L45) follows from the positive readings and conjugation of zero. The three positive columns now recover the three coordinates of every image. For an input with no image the theorem makes no existence claim.

## A symmetry test on the state itself

Let \(K(x,y,z)\) mean that \(z\) is an allowed comparison of \(x,y\). [Keep the names](ObservedCarrier.lean#L68) that appear in at least one of the three positions and call this table \(A\). Every original comparison lifts to \(A\). Test all conditions on this carrier, including the orbit equation. The result does not assert that a test on a larger type with unused names automatically descends.

[The symmetry theorem](ObservedSymmetry.lean#L102) gives the following equivalence for \(A\).

* The full previously defined condition `cl_datum` holds.
* Equivalently, a single exact symmetry moves some point and there are marks \(e,f,o\) passing [four simultaneous tests](ObservedRule.lean#L38).

Here a symmetry is a relation total in both directions. Whenever \(x\) goes to \(u\) and \(y\) goes to \(v\), one has \(A(x,y,z)\leftrightarrow A(u,v,z)\) for every unchanged output label \(z\). It need not be given as a permutation. A move witnesses \(x\ne u\). The four tests are as follows.

1. The table agrees at every triple with the saturated comparison computed from its own incidence, pairings, slides, tracks and stopping rule.
2. Each aligned name other than the exceptional mark can be reached by repeating one linked action through a midpoint. All linked actions with that midpoint give the same second image.
3. Every point with the same first reading as the proposed origin on the first pencil is the origin or a partner of \(f\).
4. For each neighbor of \(e\), a pair of columns passes [the local matching test](ObservedNearSingle.lean#L41). For points next to \(e\) and for \(f\), the test requires a reverse match and permits a joint forward match with any second point preserving incidence. The comparisons in the test quantify over all linked probes.

The conditions still have mathematical content. The word local describes which points need testing. Some of the quantifiers range over the whole table. [Local matches extend](ObservedNearSingle.lean#L68) once the silent point has been identified. The final transverse mark may differ from \(f\).

[An equivalent test](ObservedSymmetry.lean#L84) excludes a common answer allowed in every occupied cell. This also works before functionality has been proved. In a passing frame [the single negative test](ObservedRule.lean#L57) \(\neg A(e,e,e)\) suffices. Even the negation of complete stationarity suffices, where stationarity requires \(\neg(x\ne y)\) for every transition of every exact symmetry. [Proof](ObservedSymmetry.lean#L39) reads the original scan. Finishing without a step would force stationarity. A consumed step gives a silent point. Its position is fixed by the repeated motion test. The proof constructs an actual exact symmetry exchanging the unit with the recovered transverse mark. This obtains a positive witness without a general double-negation elimination rule.

[The one-element table](ObservedExamples.lean#L36) satisfies participation and all four tests. It has a common answer. This shows why mere occupancy cannot replace the movement condition in this characterization.

## From one entry to growth

Any occupied cell supplies a computation of the clock. For an already oriented neighborhood with distinct points, [the clock must change](ObservedClock.lean#L50). The proof extracts [a displacement](ObservedShift.lean#L50), rescales it, [cancels the horizontal component](ObservedMinus.lean#L55) and [runs the track to zero](ObservedZero.lean#L85). This produces [a comparison with output \(o\)](ObservedPole.lean#L39). Only after the constant row is recovered does this become an incidence. Every name that occurs in a comparison can be addressed, including those appearing only in the output position.

[The solution theorem](ObservedRule.lean#L95) proves total single-valued comparison on the participating table, an output different from each singleton input, and strict extensions of arbitrary nonempty finite batches with a new row. The extensions contain all old points and comparison outputs and keep old comparisons on the same table. For the specified update `st_step` the unique inhabited fixed state contains every point, up to pointwise equivalence. This says nothing about uniqueness of the underlying table across different models.

[Another equivalent characterization](ObservedGrowth.lean#L87) uses strict growth of every singleton, the orbit equation, repeated linked motion and the earlier neighborhood orientation condition. It does not require a supplied incidence.

## What distinguishes the real example?

[Using a single linked motion](ObservedRepeat.lean#L67) in the second test gives precisely the ordinary `WholeComparison` condition on a participating table with no common answer. [Repeating a motion](ObservedRepeat.lean#L81) is equivalent there to the conjunction of an incident reversal of two comparison outputs and an admissible odd/even response at every point, after selecting the transverse representative.

| Checked example | Reversal | Response | Full tests |
|---|---|---|---|
| [Real model](ObservedExamples.lean#L63) | Fails at every eligible pair | \(3,2\) works everywhere | Fail at every choice of marks |
| [Second model](ObservedExamples.lean#L77) | Holds at every eligible pair | Every odd/even pair fails at the unit | Fail at every choice of marks |
| [Constructive witness](ObservedEntry.lean#L63) | Exhibited | Available at each point | Hold together |

The first model permits arbitrarily long finite growth histories. The second has the correct order of decay. Both admit the ordinary generator signs. The phase in the successful case rules out identity adjunction, since a nonzero \(i\) cannot equal both \(i^*\) and \(-i\) here. Nothing in this argument singles out the complete field \(\mathbb C\) among all involutive fields. The response is the defined table relation. No physical temperature history or absolute length is deduced.

## Proof and dependency audit

[Proof log](observed-replay.log) · [Full signatures](observed-audit.json) · [Combined input](observed-input.txt) · [Prior package](StateExtension.zip)

* The 26 main modules introduce 108 theorems and 18 definitions. All 126 declarations have empty axiom lists. [Expansion of the rule](observed-basis.md) follows the types and values of `ob_rule` back to 54 project definitions, four structures with their constructors and 14 core declarations. The input is a substantial condition on a ternary relation. Unfolding names leaves the conditions in place.
* The main branch has no Mathlib or Drk imports. The replayed dependencies contain no quotient primitives, declared axioms or opaque constants. The [37 excluded modules](forbidden.txt), including the four-family search, are absent from the submitted proof graph. Some are available during elaboration of the earlier packages. Omitting the three example roots leaves 4,679 declarations including 3,539 proofs, independent of the explicit field models.
* Lean 4.29.1 replayed 14,686 submitted declarations including 10,848 proofs in a fresh environment with zero imports at trust level zero. It generated 253 further recursors for a total of 14,939 checks. A deliberately corrupted proof was rejected. The proof recording checks cover all 10,848 theorems with their hypotheses retained. The [recording theorem](ObservedEntry.lean#L37) also covers the movement witness, input, recovered frame, reversal, state law, equivalence and finite readback rule on the same table.
* Recording a proposition and reading it back requires the proved implications shown in the inventory. This process cannot erase the assumptions of a conditional theorem. The closed witness constructs a particular example within Lean's type theory. The kernel, logical rules and interpretation of the comparison relation remain part of the foundation.

## Historical statements

[Name-by-name ledger](observed-history.json) · [Constructive search](search/README.md) · [Cauchy sequences and rationals](frontier/README.md)

The historical count remains **4,845 of 7,343** proved or retained at the original statement with no declared axioms. It includes conditional propositions and generated helpers. The 2,498 unresolved names comprise 2,334 whose types use quotient primitives under the archived definitions, 162 proposition equalities, and two search statements.

Both supplementary studies are separate from the main proof graph and use earlier libraries, including Mathlib and Drk. One identifies the two historical search demands with extraction from an arithmetic test having at most one success when universal failure is impossible. The geometric proof above gets a witness by analyzing a particular return scan. An analogous proof for arbitrary checker streams remains open. The second study checks 106 of 470 supporting obligations, including 80 of 113 common to the Cauchy cases. It retains primitive quotients. Every one of the 386 relevant historical targets still has an unresolved dependency. Supporting lemmas and equivalences receive no extra credit in the ledger.

## Reproduction

In the extracted directory, verify the saved evidence, both supplements, source reconstruction and file hashes with Python's standard library.

```sh
python3 -B check_observed.py
```

Fresh Lean replays require the compiled parent modules and installed toolchain in the original verification workspace. [The runner](lean.sh) and [module paths](lean_path.txt) record this environment. The archive carries the evidence and pinned previous package. It does not bundle that toolchain or the compiled workspace.

```sh
ulimit -s 65520
python3 -B replay_observed.py
python3 -B search/replay_search.py
python3 -B frontier/replay_frontier.py
```
