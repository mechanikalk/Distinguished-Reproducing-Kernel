# When does a failed universal equal False?

**Draft, pending Lean verification.** The [source](MixedRows.lean) imports the earlier [finite rules](../../work-intrinsic-return-history-lab/ReturnFiniteRules.lean), whose sole import is Init. The [historical comparison](Comparison.lean) is a separate fragment for the earlier environment, which uses Mathlib. The [inventory](inventory.tsv) records 20 proposed theorems and three definitions. No new unconditional historical proof is counted here.

**Checked internal result.** The [mixed-row proof](../signed/SignedExactLogic.lean#L118) works on a pair selected from the named datum. Whenever a failure survives the deletion, the universal and False read at the very same zero point on opposite faces. This needs no finite-calibration input. Their [comparison under every predicate on propositions](../signed/SignedExactLogic.lean#L61) is precisely their literal equality. The [proof audit](../paths/SELECTION.md#logical-equality-and-equality-of-readings) keeps the two results separate. The older literal statements below retain their own status.

**When every statement must have a point.** On a selected pair, [totality of truth readings](../signed/SignedExactTruth.lean#L20) is equivalent to excluded middle. Under the name separation the datum provides, [literal identity with the unit test](../signed/SignedExactTruth.lean#L34) for every proposition is equivalent to excluded middle and propositional extensionality together. [Comparing the function equality tests](../signed/SignedExactTruth.lean#L56) for all small dependent functions is equivalent to dependent function extensionality. The [combined record](../signed/SignedExactTruth.lean#L91) proves these equivalences and a division law on the same pair. It leaves the historical statements about arbitrary propositions and functions open.

**A geometric occurrence of the same issue.** The [new record](../signed/SignedExactDecision.lean#L73) relates total truth readings to recovery on all carriers that pass the exchange test with the outside witness omitted. The [restriction construction](../signed/SignedExactDecision.lean#L27) starts with a full model. Retain its reference line and allow the remaining points when a given proposition is decided. The resulting relation passes the shorter test. It has a solution exactly when the proposition or its negation holds. [The details](../paths/SELECTION.md#what-an-outside-point-supplies) distinguish this universal demand from construction on a specific carrier.

## What remains after finite observations

Let \(p\) assign a proposition to each \(x:A\). Each entry is literally either \((s(x)=s(x))\) or \(\mathrm{False}\), where \(s\) is one given section of a family of types. The historical [mixedLabels](../../work-intrinsic-return-history-lab/prior/legacy-input.txt#L8464) asks for
\[
  (\forall x,\ p(x))=\mathrm{False}
\]
whenever the row has a pass and an entry equal to False.

The proposed [replacement](MixedRows.lean#L17) applies only when both a pass and a failure survive **every** finite deletion. It asks for **one** finite list \(L\), possibly empty, such that
\[
  (\forall x,\ x\notin L\to p(x))=\mathrm{False}.
\]
An ordinary contradiction is immediate for every list. A surviving failure refutes the universal. This gives the [biconditional](MixedRows.lean#L313) directly. Literal equality of propositions is the unresolved step.

The [comparison](Comparison.lean#L3) proposes equivalence of the two tests under the earlier finite inputs, dependent function extensionality on small types, double negation elimination and the rule identifying a function's self-equality with the universal of its pointwise self-equalities. The two logical principles come from the earlier [test for a changed name](../../work-intrinsic-return-history-lab/prior/legacy-input.txt#L9238) in the combined equivalence. Deriving that test from the primitive geometric datum remains open.

## Why one deletion would suffice

1. **Recover absorption.** On \(\mathbb N\times\mathrm{Bool}\) put \(t=t\) at each true bit and False at each false bit. Beyond any finite list there is a fresh pair of both kinds. If the remaining universal equals False, [extract a passing entry](MixedRows.lean#L153) by the insertion rule. This gives \(((t=t)\land\mathrm{False})=\mathrm{False}\) for any small \(t\).
2. **Restore a list.** The [guarded expansion](MixedRows.lean#L53) peels off the entries of a finite list, retaining the original guard on the rest. Repetition is permitted. A failed entry in the full row supplies a factor False. Associativity and absorption remove all the peeled entries against this factor.
3. **Finitely many failures.** Use success itself as the guard. The remaining universal of \(p(x)\to p(x)\) is [one function's self-equality](MixedRows.lean#L111). The function sends \(x\) and a lifted proof of \(p(x)\) to \(s(x)\). When the entry fails, the lifted proof domain is empty. Absorption handles the resulting diagonal.
4. **Finitely many successes.** Use failure as the guard. The remaining test becomes a universal of \(\neg p(x)\to\mathrm{False}\). Extracting one failure means an extra False leaves this test unchanged. Filling in the finitely many gaps with False reduces it to the [constant test](MixedRows.lean#L93).
5. **Both sides survive.** Apply the proposed replacement and restore its deleted list. Conversely, the original rule immediately gives the empty deletion.

The [full comparison](Comparison.lean#L21) keeps the same 172 historical instances and the same two extra universe instances as [finiteCalibration](../../work-intrinsic-return-history-lab/Boundary.lean#L51). Only the mixed-label condition changes. This is a narrowing of where an equality must be supplied. It does not yet eliminate that equality.

## Historical ledger

The [name-by-name crosswalk](helpers.tsv) matches the archived tests to the [earlier index](../../work-intrinsic-symmetry-core/logic/logic-index.md) and [historical signatures](../../work-intrinsic-return-row-orbit/historical.tsv). The 153 open simplifier equalities have 33 distinct printed forms after removing declaration names. The earlier index records 151 proved biconditional counterparts. Two remain pending.

| Test | Mathematical content of the biconditional |
|---|---|
| t047 | Two dependent functions are equal exactly when their values agree everywhere. |
| t111 | In a group with zero, \(a/b=0\) exactly when \(a=0\) or \(b=0\). |

These are the simplification steps used inside the cross-pole and spread proofs. The index distinguishes them from the geometric conclusions themselves. The first seven forms account for 119 of the 153 names.

## What the offline check can show

Run `python3 -B logic/check.py` from the parent folder. This reads six pinned inputs, streams the historical ledger, checks the proposed substitution and the audit-command inventory, and tests finite examples. No compiler runs. For later verification the core module needs the finite rules on its import path. The comparison belongs immediately after Boundary.lean in the earlier Concise.Front.Filter namespace, with both core modules available.

The [example calculation](check.py) uses ordered codes \(W<F<D<U\), where \(W,F\) denote failure and \(D,U\) denote success. Conjunction takes the minimum, and a disabled entry contributes \(U\). A finite universal takes the minimum with empty value \(U\). For an infinite row, assign \(W\) when success and failure both occur infinitely often. Otherwise use the minimum.

Inserting one observation respects this calculation. A single change preserves which values occur infinitely often, and \(W\) absorbs every value under minimum. But an alternating row of \(F,D\) still evaluates to \(W\) after any finite deletion, so it fails the literal test for \(F\). This isolates a limitation of the insertion calculation. The example interprets only these operations on codes. It establishes no independence result about Lean or the CH²/CP² datum.
