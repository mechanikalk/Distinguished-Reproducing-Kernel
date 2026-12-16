# Binary return and the two adjoints

[Input](BinaryReturnDatum.lean#L36) · [Operators](BinaryReturnOperators.lean#L87) · [Closed example](BinaryReturnEntry.lean#L61) · [Theorem inventory](binary-inventory.md) · [Expanded definitions](binary-basis.md)

## Which operator belongs to each side?

In the coordinates constructed from the comparison table, write \(h(x,y)=x_1y_1^*+x_2y_2^*\). On triples \((t,x),(s,y)\) the forms are \(P=ts^*+h(x,y)\) and \(N=ts^*-h(x,y)\). The adjoint depends on the form. The two sides refer to the CP² and CH² sign conventions.

| Operator | Positive form \(P\), compact side | Indefinite form \(N\), hyperbolic side |
|---|---|---|
| Boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_w(t,x)=(-h(x,w),tw)\) | Skew-adjoint | Self-adjoint |

Each generator is skew-adjoint for its own form. For a nonzero direction the proof gives a concrete failure of self-adjointness there. Both squares are self-adjoint for their respective forms. One phase \(i\), with \(i^*=-i\) and \(i^2=-1\), works in every direction. In particular,

\[
 C_{iv} B_w=B_v C_{iw},\qquad C_{iv}C_{iw}=-B_v B_w .
\]

The second law gives opposite squares for \(v=w\). These are equalities of readings in the recovered scalar codes. Two entries in reverse order exhibit \(i\) and \(-i\). The result concerns the recovered Hermitian forms. Identifying the completed scalar field with the usual complex numbers and proving an unrestricted classification of geometries are separate questions.

## What the construction starts with

The free data of **br_datum** are a type of points and a binary relation \(Q\). The marks \(e,f,o\) are quantified. The formula does not supply a comparison table, a field, a dimension parameter, a cubic exponent, a phase or an energy scale. It does specify how to test a candidate relation. The tests are substantive constraints.

1. [Compute an answer relation](BinaryReturnTable.lean) \(A(x,y,z)\) from \(Q,e,f,o\). Use incidence probes to locate the two arguments relative to the first axis. Compare a pair with that axis under paired motions and shift the matched entry by a slide. A scan under the symmetries of the probes uses projections in both directions until the remaining motions are exhausted. Track the shifted entry alongside the first diagonal entry to the end of that scan. This description is relational. It does not assert a terminating search procedure.
2. [Require exact return](BinaryReturnLaw.lean) of the binary relation. A pair is incident precisely when, in at least one order, it has an answer with a constant row. Every point must have a diagonal answer and must differ from every such answer. The local test **rl_patch** compares neighbors of \(e\) and the mark \(f\). It requires reverse matching unique up to incidence rows and simultaneous forward matching of pairs that preserves probe readings, with one alignment condition.
3. Require **rl_round**. For each radial point other than the origin there is an intermediate point such that using the same motion twice, first from \(e\) to that intermediate point, gives precisely the required endpoint. Motions are tested as pairs using the incidences of \(Q\). The weaker **rl_once** asks for a single application from \(e\) with the endpoint determined even among names with the same row.

[br_plain](BinaryReturnLaw.lean#L95) proves that the weaker version is equivalent to the old **Start** condition after binding the transverse mark. [br_hit](BinaryReturnHit.lean) constructs an incident pair. This removes the need to supply a moving symmetry or positive incidence separately. [br_iff](BinaryReturnDatum.lean#L39) proves that the full test is equivalent to existence of a table satisfying **cl_datum** whose incidence is \(Q\). [br_fibre](BinaryReturnClass.lean) recovers every such table up to pointwise agreement.

## Which constraints distinguish the models?

For any single return realizing \(Q\), [br_products](BinaryReturnProducts.lean#L35) gives a test of full return in both directions. It requires a direction map satisfying both product laws together with a response at every point. For a diagonal answer \(d\), a response at \(a/b\) means finding a norm value \(w=uu^*\) with \(d^a w^b=1\). Here \(a>b>0\), \(a\) is odd and \(b\) is even. These integers may vary from point to point.

| Checked example | Both adjoint signs | One map for both product laws | Response test | Full binary return |
|---|---|---|---|---|
| [Real scalar model](BinaryReturnProducts.lean#L69) | Yes | Impossible | Yes, at 3/2 everywhere | No |
| [Model admitting a skew phase](BinaryReturnProducts.lean#L95) | Yes | Yes | Fails at the unit for every allowed pair | No |
| [Closed witness](BinaryReturnEntry.lean#L61) | Yes | Yes | Yes | Yes |

The real example uses the constructed **Euclid.Line**. It also admits [arbitrarily long finite growth histories](BinaryReturnExamples.lean#L42). The other example already has the sharp decay threshold. [br_all](BinaryReturnDatum.lean#L62) shows why changing the chosen marks cannot rescue a failed graph.

No linearity assumption on the direction map is needed. [br_phase](BinaryReturnProducts.lean#L55) proves that the involution is nontrivial and every admissible map scales all directions by one of the same two opposite phases. [br_ceiling](BinaryReturnProducts.lean#L44) gives an equivalent version with responses at \((2^{k+1}+1)/2^{k+1}\) for arbitrarily large \(k\) at each point. This is an algebraic statement about response ratios. No physical clock, cosmological expansion law or absolute length follows here.

## How much is fixed?

**The cubic.** [br_measure](BinaryReturnUnit.lean#L39) identifies the computed answer with the compact cubic and recovers projective quadrance and spread. The joint single-return tests already suffice. Taking \(e\) as the unit, let \(t=e+e\) and let \(d\) be the answer at \((e,e)\). [bn_nat_degree](BinaryReturnNat.lean#L72) proves \(t^n=d\) exactly for \(n=3\). Two such exponents would give equal powers of \(d\) by multiplying exponents in opposite orders. Strict growth at a live diagonal forces equality of the exponents. [br_width](BinaryReturnDegree.lean#L36) also recovers the exponent as the point \(t+e\) using only projective operations. [br_survey](BinaryReturnDegree.lean#L53) proves that a competing **SurveyInput** table on this graph with the same first mark and origin agrees everywhere exactly when it shares an answer at that single entry. The survey conditions restrict the competitor. The comparison does not range over arbitrary functions interpolating a point.

**The unit.** For a fixed returned table, [br_scale](BinaryReturnDatum.lean#L72) proves that only multiplication by the unit preserves every answer. On the same binary graph, the origin is common and the output at the origin determines the whole returned table. [br_opposite](BinaryReturnOpposite.lean#L73) constructs a different admissible unit \(a\) with \(a+e=o\). The two tables give different outputs at the origin despite having exactly the same simultaneous and paired actions.

**The symmetry.** Distinguish preserving the label when both inputs move from moving all three names together. [br_not_fixed](BinaryReturnClass.lean#L68) constructs, for every full solution, a symmetry preserving labels that fails as a simultaneous motion of all three names in that solution. [br_class](BinaryReturnClass.lean#L49) proves that any two full solutions on the graph are related by a symmetry preserving the operations, both signed duals, both measurement pairs and their domains. A probe symmetry does this exactly when it carries the first unit to the second. These are relations between point names. Agreement of tables is pointwise logical equivalence.

## What still enters the argument?

The [dependency expansion](binary-basis.md) of **br_datum** contains 42 project definitions, five structures with their five constructors and 14 core logical declarations. It includes comparisons against all admissible dilations, a grid built from two marks, paired motions, stabilization and closure under repeated steps. The two-mark grid and the form of the tests encode geometric choices. Deriving those choices from general preservation and growth alone, excluding all other dimensions and obtaining a unique graph remain open. The count of definitions measures the language of this test. It is not a count of independent assumptions.

[br_record](BinaryReturnEntry.lean#L37) records the tests, the equivalence with solution existence, the measurements and the finite readback rule in the constructed table. At every finite depth the readback theorem retains its logical hypotheses. Recording a conditional theorem does not establish its premise. [br_exists](BinaryReturnEntry.lean#L61) has no field or nonemptiness premise and gives a concrete existence theorem in Lean. This does not derive Lean's kernel rules from the datum.

## Kernel audit

[Replay log](binary-replay.log) · [Combined input](binary-input.txt) · [Full dependency types](binary-audit.json) · [Pinned parent](RelationalSymmetry.zip)

* The 33 Lean modules introduce 142 theorems and 11 definitions. Every root prints an empty axiom list. Five closed model results are isolated from the general proofs. The latter depend on 4,909 declarations including 3,697 proofs.
* The main argument uses neither Mathlib nor Drk. It avoids the [37 excluded modules](forbidden.txt) in its submitted dependencies, including the four-family search. There are no opaque declarations, quotient primitives, declared axioms or admitted proofs in this replay.
* Lean 4.29.1 checked 14,797 submitted declarations including 10,940 proofs, plus 253 generated recursors, starting from an empty kernel environment at trust level zero. The deliberately corrupted proof was rejected. Each of the three recording checks covered all 10,940 theorem declarations with hypotheses retained.
* The source elaborator loads existing modules. Zero imports refers to the fresh kernel environment, which checks the collected dependency closure. The claims concern the proved statements and this replay within Lean's type theory.

## Historical obligations

[Historical ledger](binary-history.json) · [Arithmetic supplement](numbers/README.md) · [Equality supplement](equality/README.md)

**4,908 of 7,343** original names retain or recover proofs of their original statements with no declared axioms. Conditional statements and generated helpers are counted. The 2,435 open names comprise 2,271 with dependencies in their original types, 162 proposition equalities and two search statements. No additional historical credit is claimed for a reduction or for a new theorem here.

The arithmetic supplement adds 69 proofs of supporting obligations, reaching 215 of 470. Eight remaining historical statements whose types have cleared follow together from three historical logical rules. Those rules remain open. The equality supplement reduces the 162 equalities to 13 original schemes and two tests on reflexive equations with the stated universe specializations. It also isolates the extra step needed for propositional extensionality under that family. Neither this reduction nor the algebraic test establishes logical independence.

These two separate replays use historical library definitions, including Mathlib and Drk. The arithmetic replay uses primitive quotients without quotient soundness. Neither supplement feeds the main geometric argument.

## Verification

The portable integrity check uses Python's standard library. It reconstructs the input, compares the recorded evidence, checks the two supplements and verifies the file hashes.

```sh
python3 -B check_binary.py
```

For a fresh Lean replay, use the original verification workspace with its compiled dependencies, [runner](lean.sh) and [module paths](lean_path.txt). The archive includes the pinned earlier sources and evidence. The installed toolchain and compiled workspace are external to the archive.

```sh
ulimit -s 65520
python3 -B replay_binary.py
python3 -B numbers/replay_numbers.py
python3 -B equality/replay_equality.py
```
