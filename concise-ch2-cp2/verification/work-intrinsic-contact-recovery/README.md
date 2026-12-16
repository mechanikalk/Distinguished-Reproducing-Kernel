# Recovering the origin and the compact comparison

This directory extends the [binary motion proof](../work-intrinsic-binary-motion/README.md) in the separate concise development. The [growth and scale results](thermal/README.md) use this result and have a separate check.

## The reduction

[Contact.criterion](ContactTable.lean#L52) works on an arbitrary type of points, a binary relation Q and two marks e and f. It proves

```
Contact.Test Q e f ∧ (¬ ∀ x y, Q x y) ↔
  ∃ o K, Equivalent Q (Links K) ∧ Repeat.Law K e f o
```

[Contact.unmarked](ContactTable.lean#L63) existentially quantifies the marks on both sides. The [standalone statement](proofs/Datum.lean) gives the definitions from the binary relation up. Its [input inventory](Inputs.md) counts 49 project declarations behind the test, down from 55 behind Binary.Law. This counts dependencies, including generated ones. It does not count independent assumptions.

The test no longer supplies a named origin, a witness to its existence or a calibrated slide. If there is an origin, the test still requires reversal on a section, thinness, two sections, exchange of the axes and the sweep condition. There must also be a ray-preserving incidence correspondence taking e to i and i to a neighbour of e. Every fast printed graph for that i must have exactly one intersection. Such graphs must reach or meet each non-origin axial point. These are substantive joint constraints.

## How the recovery works

1. [The silent graph](ContactSilent.lean) prints only origins. If no origin exists the graph has no samples, so every point would meet it. Uniqueness and two distinct points rule that out. The proof analyzes any proposed edge at the endpoint directly to recover an actual origin constructively. A radius witness then supplies a compatible sum. [Local reversal](ContactLocal.lean) suffices to recover the global structure and the slide.
2. [The axial motion](ContactAxis.lean) leaves two possibilities, a self-incidence at e or the negative unit. In the first case [a binary graph](ContactPulse.lean) is fast while [its balls](ContactBall.lean) exclude a common endpoint. [Calibration](ContactRoot.lean#L53) only needs uniqueness for the silent graph and existence for binary graphs. It uses neither the coverage condition nor the later commutation theorem.
3. [Noncollapse](ContactSplit.lean) is equivalent under the test to the existence of distinct points. Absence of a solution under the test is equivalent to all points being equal and all pairs incident. The singleton example passes the test. This argument does not presume a decision between the two cases.
4. [Selection and recovery](ContactTable.lean) give global symmetry, irreflexivity, commutation, Start, the projective chart and point logic. At the fixed marks the compact cubic comparison is unique up to pointwise agreement. Its signed partner has a pole. The induced incidence passes the same test. The recovered origin, calibrated slide and recovery rule can be recorded in the solution.

This proves conditional reconstruction. It leaves open the production of a proper instance from the initial return requirement and the identification of the analytic complex spaces. The [countable model](ContactRecoveryEntry.lean) passes Start and the coverage and uniqueness tests but fails total convergence. [Contact.decisions](ContactDecision.lean) derives the weak limited principle of omniscience for binary sequences from any proper instance. The proofs use Lean's underlying logic and inductive types. VerifiedBit records a proved proposition. Membership by itself supplies no independent proof of a premise.

## Checks

The [source inventory](Declarations.md) covers 49 theorems and one explicit definition in 12 modules. [The combined graph](probes/declarations.jsonl) includes generated declarations and all inherited dependencies. [The audit](contact-audit.json) records all 51 local declarations, with empty axiom lists. The full replay starts with an empty kernel environment at trust level zero. It submits 13,187 declarations including 9,612 proofs. The kernel generates another 249 recursors. Each proof is checked for membership on the constructed table and separately for membership in every full realization.

No Mathlib or Drk module is imported. The inherited elaboration path includes 37 historical selection modules. The replay rejects every declaration from those modules. Four historical controls in [Scope](probes/Scope.log) exhibit the three standard axioms separately. The detached archive covers Contact.select and its dependencies only. It checks 5,419 declarations including 4,023 proofs, and 4,024 conditional membership proofs including the recording rule. The checker compares the criterion and all 108 project dependencies of its statement with the separately elaborated Datum file. The full replay stays in memory to limit disk use.

Run from this directory with Lean 4.29.1 and the local predecessor builds available.

```sh
python3 -B check_entrypoint.py
python3 -B probes/query.py Contact.select --to Contact.silent
python3 -B proofs/recheck.py
python3 -B proofs/negative.py
python3 -B check_entrypoint.py --rebuild
```

The default check validates both clean receipts, inherited hashes, inventories and dependency constraints. The last command repeats the expensive compilation, graph extraction, detached checks and nine deliberate formula changes. Only the files in proofs/ are needed for the two detached checks with the matching Lean binary. Set CONTACT_LEAN_ROOT to the toolchain directory if it has moved.
