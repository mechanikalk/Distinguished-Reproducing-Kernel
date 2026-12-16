# Which historical equalities still require a proof?

[Lean supplement](Boundary.lean) · [Combined checked source](legacy-input.txt) · [Replay evidence](legacy-audit.json)

## Exact reduction

Let H stand for the 153 historical simplification statements, the two proof-search statements and eight additional historical conclusions at their pinned universe instances. The preceding work derived an equivalence between H and 21 of its simplification statements together with double negation elimination.

[diagonalExact](Boundary.lean#L301) proves the following equivalence in both directions.

```lean
(baseRules ∧ diagonals) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual
```

[baseRules](Boundary.lean#L3) keeps eleven of the original simplification statements and double negation elimination. The eleven are 1, 34, 36, 40, 42, 45, 46, 47, 48, 50 and 54. They cover the numeral inequality test, certificate polarity, constant universal quantification, list membership under append, negated disjunction, empty and singleton list membership, equality of dependent functions, list universal testing, insertion under a restricted universal quantifier and conjunction associativity.

The ten other statements in the earlier reduction are equivalent, under that base, to laws involving only self-equalities. Write \(D(x)\) for the proposition \(x=x\). Every equality of propositions below is literal Lean equality. Its truth as a logical equivalence would be insufficient for this historical comparison.

| Historical numbers | Remaining self-equality laws |
|---|---|
| [31, 32, 33, 87, 88, 89](Boundary.lean#L78) | For both syntax trees a leaf keeps its argument's \(D\). A binary node gives the conjunction of its children's \(D\)'s. For a tree \(x\), conjoining \(D(x)\) with false in either order returns false. |
| [37](Boundary.lean#L109) | The empty list's \(D\) is idempotent under conjunction. It absorbs a false conjunct when the element type is inhabited. |
| [79](Boundary.lean#L143) | For multiplication with absorbing zero and without zero divisors, \(D(0)\) is idempotent under disjunction. |
| [39, 43](Boundary.lean#L284) | For a natural number \(j\), negating \(D(j)\) or conjoining false on its left gives false. Conjoining \((\mathrm{true}=\mathrm{true})\) on its left gives \(D(j)\). |

The last row uses the zero law. For every natural number \(j\), [natOr](Boundary.lean#L175) makes \(j\) the absorbing zero by setting \(a*b=j\) when \(a=j\), and \(a*b=b\) otherwise. This operation has no zero divisors. It supplies disjunction idempotence separately at each \(j\). The [induction on a register list](Boundary.lean#L196) now reduces membership to either \(D(j)\) or false. The proof needs no equality between \(D(j)\) and \(D(k)\) for different registers.

## A sufficient uniformity condition

[commonValue](Boundary.lean#L320) asks whether every self-comparison in a small type is literally the proposition \(\mathrm{true}=\mathrm{true}\). With this condition the eleven helpers and double negation elimination alone [are equivalent to H](Boundary.lean#L357). Under the previous six helpers and double negation elimination, [fixedEquality](Boundary.lean#L362) characterizes this condition by asking that coding fix the equality statements of small types.

With those same six helpers, double negation elimination and commonValue, [equalityPresentation](Boundary.lean#L374) proves that propositional extensionality is equivalent to every proposition being literally some small-type equality statement. The extra representation property would still require a proof.

The exact reduction does not assume commonValue or propositional extensionality. No proof of the eleven helpers or the diagonal laws from the bare datum has been obtained. The reduction claims no minimality, independence or new unconditional historical credit.

## Audit

The [report](legacy-audit.json) and [log](legacy-replay.log) cover 35 new declarations including 24 theorem roots. The input was rebuilt from the pinned parent archive and [Boundary.lean](Boundary.lean), which is a supplement inserted in the earlier namespace. The replay compares all 163 historical type expressions and their universe parameters with the original declarations. Historical support proofs with matching signatures are substituted according to the pinned replay's repair list. This separate comparison includes selected Mathlib and Drk declarations, opaque helpers and primitive quotients. The empty-environment replay checked 7,421 declarations at trust level zero, including 4,532 submitted proofs. Every root has an empty axiom list, and the kernel rejected corrupted proof terms for all 24 theorem roots. The four individual diagonal reductions reach neither opaque constants nor quotient primitives.

Run the evidence check from this folder using `python3 -B check_legacy.py`. On the original installation, `ulimit -s 65520` followed by `python3 -B replay_legacy.py` also rebuilds and compares the kernel evidence. The fresh run needs the historical compiled workspace.
