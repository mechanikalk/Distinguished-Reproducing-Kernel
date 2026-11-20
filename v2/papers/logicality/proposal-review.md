# Review of the proposed Gödel completion

The [submitted proposal](verification/proposals/2026-10-27-godel-fixed-point.txt)
contains useful formula-coding and semantic-diagonal constructions. Its claim to
close native execution, quantified derivability, Gödel incompleteness and the
paper's authority obligations does not follow from its definitions.

## Exact checker limitation

The proposed `checkQProof` is exactly

```lean
(formulaCode % 5 == 0) && checkArithmeticProof proofCode (formulaCode / 5)
```

It accepts only atomic equality formulas. It rejects every conjunction,
disjunction, negation and existential regardless of proof code. The proposed
unprovability argument explicitly uses its sentence's outer existential tag 4.
The same rejection applies to the native-true formula `∃ r₀, r₀ = r₀`.

The isolated [checker diagnostic](verification/proposals/2026-10-27-atomic-checker-audit.lean.txt)
and its [successful Lean output](verification/proposals/2026-10-27-atomic-checker-audit.log)
prove those exclusions while also proving that the true existential has the
actual full reproductive event. This is a limitation of that proposed checker,
not a counterexample to the full reproductive datum or the Logicality paper.
No such checker is installed as the active quantified proof calculus.

Soundness of atomic proof embedding remains useful. Calling the accepted inputs
`NFormula` codes does not supply quantified inference rules, internal proofs of
representation or diagonal equivalence, or a sufficiently strong internal theory.
The underlying mismatch is between encoded syntactic carriers, not a Lean
argument-type error: both raw checker arguments are natural numbers, and every
natural already decodes as an equation. Feeding a formula code directly to that
checker therefore denotes a different equation unless a correspondence is
proved. The factor-five/tag-zero wrapper establishes that correspondence for
atomic equality formulas only.

## Retained construction and scope

`FormulaCoding.lean` proves the five-tag formula coding, decoder roundtrip,
injectivity, surjectivity and exact raw-code decoding. `FormulaDiagonal.lean`
proves numeral instantiation by binding, its represented code operation, and
the native semantic diagonal identity using the existing full-state semantics.
These constructions introduce no checker/truth atoms or new admission premise.

For an arbitrary target, the exact identity updates **both** register 0 to the
template code and register 1 to the resulting formula's code. A target that reads
register 0 observes that assignment. Other free registers can remain, so the
arbitrary-target result is not automatically a closed sentence. The added `FormulaScope.lean` computes free registers and proves the closed
sentence result when the target has only its code input free. It also proves when
the extra register-0 update can be removed. These are explicit syntax conditions,
not fields added to the reproductive datum. Bindings 20–24 inside the
arithmetic graph do not capture occurrences in its sibling target.

The code operation is a finite expression in the existing `Nat.pair` operation.
That operation is piecewise polynomial; the proposal's claim of a single
closed-form polynomial is not established. The existing expanded pairing formula
nevertheless represents the code operation exactly.

## What remains outside the supplied proof

The proposal contains no construction identifying recursive checker execution
with native reproductive development. Graph interpretation and preservation
under the full successor do not supply that execution claim.

Its orbit-admission theorem does not mention the Gödel formula; it specializes
the existing generic admission results for prepared states. Its witness theorem
uses `prepareRegisters s ρ` for arbitrary `ρ`, without designated storage of the
sentence code and internal proof/truth status. These facts alone do not realize
the paper's whole witness, identify its intended internal theory, establish
internal authority/nonderivability, or prove that semantic import changes its
reproduced basis. The added `FormulaWitness.lean` stores the actual formula code and every
valuation entry in native numeral sections while retaining every source section.
Its truth readout decodes that stored code and applies native interpretation;
no status bit is assigned. Exact admission, successor, event and four-cycle
correspondence are proved. `FormulaScope.lean` connects this actual carrier to
the closed diagonal construction. These results improve the syntax/carriage
bridge and leave the internal calculus and whole Gödel status/authority
obligations open.

## Direct compilation evidence

The [exact extracted module](verification/proposals/2026-10-27-godel-fixed-point-original.lean.txt)
was checked with the current Lean project. It failed with four errors:

- The diagonal-code graph proof leaves existential witnesses unresolved.
- The diagonal-equivalence proof leaves a register-update simplification unresolved.
- The proposed quantified-checker graph leaves a nested existential/update unresolved.
- The unprovability tag proof using `rfl` reaches the recursion-depth limit.

The [original compilation log](verification/proposals/2026-10-27-godel-fixed-point-original-check.log)
records the errors and unused-simplification warnings. These proof-script issues
are repairable, but the supplied module is not a verified drop-in solution.
Repairing them would still leave the checker and authority scope limitations
above. The archived proposal and diagnostic sources are review evidence and are
not imported by Logicality.

The workspace baseline used here was rechecked against its current verification
record. The attachment contains the review and proposed code, not the two named
export files; their claimed mutual hash identity is not independently certified
by this review.

## Subsequent quantified blueprint

The later 2026-10-28 blueprint is implemented and reviewed separately in
[quantified-incompleteness.md](quantified-incompleteness.md). Its checker accepts
the exact existential/conjunction diagonal wrapper, and its unprovability proof
uses soundness and semantic diagonalization. The atomic-checker diagnostic above
remains evidence about the earlier proposal, not about the new `NProof` calculus.
