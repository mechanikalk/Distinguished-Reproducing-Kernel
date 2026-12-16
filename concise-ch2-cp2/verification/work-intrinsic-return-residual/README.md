# One two-step comparison and the compact dual

[The two operators](ReturnResidualOperators.lean#L36) · [Joint criterion](ReturnResidualBalance.lean#L66) · [Real obstruction](ReturnResidualModels.lean#L36) · [Incidence input](ReturnResidualTest.lean#L38) · [Recovery](ReturnResidualMarked.lean#L40) · [Closed example](ReturnResidualSolution.lean#L68)

## The operators and the geometry

The products distinguish the two constructions. Write \(h(u,v)=u_1v_1^\dagger+u_2v_2^\dagger\), with \(H_\pm((t,u),(s,v))=ts^\dagger\pm h(u,v)\). The compact chart uses \(H_+\) and the hyperbolic chart uses \(H_-\). Set

\[
 B_v(t,u)=(h(u,v),tv),\qquad C_v(t,u)=(-h(u,v),tv).
\]

| Construction | Compact \(H_+\) | Hyperbolic \(H_-\) |
|---|---|---|
| Hyperbolic generator \(B_v\) | self-adjoint | skew-adjoint |
| Compact generator \(C_v\) | skew-adjoint | self-adjoint |
| Hyperbolic product \(S=B_v^2\) | self-adjoint | self-adjoint |
| Compact product \(A=C_{Iv}C_v\) | skew-adjoint | skew-adjoint |

The generator classification is in the [previous package](ReturnContact.zip). The last two rows follow from a purely relational experiment below. The adjoint identity holds for both forms, including on triples outside a choice of projective domain. Equalities in the operator statements compare the represented values.

For example, take \(v=(1,0)\). Then \(S(t,x,y)=(t,x,0)\) and \(A(t,x,y)=(It,-Ix,0)\). These commute, \(A^2=-S^2\), and both act nontrivially on the time axis. This calculation uses the phase relations \(I^\dagger=-I\) and \(I^2=-1\).

## A test with no chosen origin, unit or radius in the observation

Work first on a returning chart, with \(Q=\mathrm{Links}(K)\). A paired motion \((M,N)\) consists of two total, onto line motions preserving incidence jointly. A common motion \(D\) acts in both slots. All three can be relations. Look for the following configuration once, anywhere in the chart.

\[
 x\xrightarrow{M}z\xleftarrow{N}b\xrightarrow{D}t\xrightarrow{D}y,
 \qquad Q(y,x).
\]

[Moving the two steps across the meeting](ReturnResidualMeeting.lean#L37) proves that for **any** \(z\xrightarrow{D}u\xrightarrow{D}v\), the last comparison is equivalent to \(Q(v,z)\). The paired legs may move the starting point. The forced unit radius belongs to **\(z\)**.

[Lean proves](ReturnResidualOperators.lean#L36) that \(h(z,z)=1\) in the recovered pairing and the very same \(D\) acts as multiplication by a phase \(I\) everywhere. Four successive applications return the original row. For every direction the two products above satisfy \(AS=SA\), \(A^2=-S^2\) and the two adjoint identities. In particular one does not supply an imaginary unit when performing the test. Reversing the orientation remains possible.

[Existence of this configuration](ReturnResidualMeeting.lean#L50) is equivalent to the earlier joint product test for two correspondences with nonzero displacements. Its proof uses the returning chart. No thermal response is needed for that equivalence.

## What has to hold simultaneously

On the returning chart, [the entire two-step axial condition](ReturnResidualTwo.lean#L35) is equivalent to the conjunction of the following two requirements.

1. For **each** paired motion, take **one** of its arrows \(x\to y\) with live input. There must be some paired \(U,V\) and common \(D\) with \(x\xrightarrow{U} z\xleftarrow{V} b\xrightarrow{D} y\). The arrow and witnesses can depend on the motion.
2. Find **one** two-step configuration as above, ending in incidence with its starting point.

The [equivalence](ReturnResidualBalance.lean#L66) recovers a two-step path from \(e\) to every radial point other than \(o\). The [same criterion](ReturnResidualBalance.lean#L57) says exactly that every point has the specified \(3,2\) temperature response and the joint operator test succeeds. The explicit temperature law is a consequence of the first requirement alone.

[Both separations are checked](ReturnResidualModels.lean#L36). A constructed real example admits the individual generator signs and the temperature responses but has no such two-step configuration. Another example has that configuration, expansion and a continuing history, yet lacks even the response at \(e\). The real example is one constructed chart. These checks do not classify all possible fields or prove analytic completeness.

## Deriving the chart from the incidence relation

For a general relation the returning chart cannot be used as an initial premise. The separate [input](ReturnResidualTest.lean#L38) takes \(Q,e,o\). It requires symmetry, distinct marks, the previous local shift condition, [paths](ReturnResidualPath.lean#L36), [one surviving edge for each two common motions](ReturnResidualFaithful.lean#L59), and a turn taking each point to the axis with [two restricted kinds of edge tests](ReturnResidualTurn.lean#L36). The [complete inventory](residual-inputs.md) unfolds the terminology.

The previous input tested the composite of every path against all paired motions. That requirement is gone. Turns only test pairs whose partners agree or are reverses. Neither endpoint of the surviving edge needs to be marked.

1. [The origin](ReturnResidualOrigin.lean#L61) follows before any crossing tests. [Agreement at a live input](ReturnResidualFaithful.lean#L38) extends to agreement on every row. One incidence then gives [agreement for the two orders](ReturnResidualCommute.lean#L36). The [factorization of a turn test](ReturnResidualTurn.lean#L40) gives all the probe comparisons.
2. [Build a separated chart](ReturnResidualPlane.lean#L34) and [shorten each return](ReturnResidualPath.lean#L71). At this point the scalar products may still depend on order. The [adjoint construction](ReturnResidualAdjoint.lean#L48) only needs order reversal at the unit contact. A [meeting](ReturnResidualScalar.lean#L51) now reads \(a=d^2b\), \(b=z^\dagger z\), with \(d\) unitary.
3. If \(a\) is unitary, \(b\) is both a norm square and unitary. [Anisotropy forces \(b=1\)](ReturnResidualPhase.lean#L52). The opposite unit therefore has a unitary half \(i\). The [common motions](ReturnResidualUnit.lean#L61) give commutation of all unitary factors.
4. A nonzero square \(b\) cannot satisfy \(ib=b(-i)\). [Conjugating it](ReturnResidualOpposite.lean#L56) would give two squares summing to zero. Cancelling the unitary square in the polar factorization extends this obstruction to all live scalars. Since \(ix-xi\) satisfies that intertwining equation, [the phase is central](ReturnResidualBlock.lean#L63). [Two applications of the Cayley argument](ReturnResidualRing.lean#L38) give full scalar commutation.

The [two-way proof](ReturnResidualMarked.lean#L40) restores the earlier criterion and [all paired tests](ReturnResidualMarked.lean#L74). This reduces which comparisons must be checked. The surviving incidence conditions still need justification from any proposed more primitive datum. No four-family exhaustion is used.

[Recovery](ReturnResidualSolution.lean#L37) includes both comparison tables, the intrinsic chart, point logic and the non-real phase. [Rebuilding](ReturnResidualSolution.lean#L54) preserves the criterion, quadrance, spread and the recording law. [Existence](ReturnResidualSolution.lean#L68) includes repeated names, preservation of old comparisons and strict growth at every finite stage. A proof can be recorded in the solution. Its recording still uses the proof.

## Scope of the audit

[Statements](residual-inventory.md) · [Inputs](residual-inputs.md) · [Signatures](residual-audit.json) · [Combined source](residual-input.txt) · [Kernel log](residual-replay.log) · [Historical ledger](residual-history.json)

* The 24 new intrinsic files contain 64 theorems and seven definitions. All 71 have empty axiom lists. Five new definitions occur in the input. Its dependency graph has 18 project definitions, two structures with their constructors and 14 core logical declarations. Reducing the number of tests and reducing the number of names are different counts.
* The general results reach 5,562 declarations, including 4,253 theorems, without a field model. The turn and order arguments reach 117 declarations. The origin and path reduction reach 179. Neither group uses a chart or a temperature law. The scalar argument and adjoint construction reach 520 declarations. The two-step observation and operator argument reach 4,032, without a temperature premise.
* Including the three closed examples, two runs gave byte-identical source, logs and reports. The checker submitted 15,394 declarations including 11,450 proofs, and regenerated 250 recursors in an empty kernel at trust level zero. It checked 15,644 declarations, rejected a corrupted proof, and checked the recording rules for all 11,450 proofs. The intrinsic closure contains no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. Lean's type theory and kernel rules remain in use.
* The record of the original 7,343 statements remains at 4,908 retained. The 2,435 outstanding statements comprise 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two search statements. These numbers refer to that original inventory. The newer results above are counted separately.

The [logical supplement](legacy/README.md) reduces a conjunction of 163 historical statements to seven of the original helpers and explicit residual conditions, including double negation elimination. The [search supplement](types/README.md) reduces five historical signatures on a returning chart to recurrence of a representing point for arbitrarily large cutoffs of certain axial regions. The representing point exists uniquely at every bounded cutoff. The recurrence step is open. These groups overlap. The historical comparisons use selected Mathlib and Drk declarations, with `propext` and `Quot.sound` in the broader comparison. Neither supplement adds unconditional historical credit.

## Verification

The [parent archive](ReturnContact.zip) is pinned by SHA-256. In this directory the offline check uses Python's standard library and the saved evidence.

```sh
python3 -B check_residual.py
```

The fresh kernel replay uses the original Lean 4.29.1 installation and the previous compiled modules listed in [lean_path.txt](lean_path.txt) for elaboration. It checks the resulting dependency closure again in an empty environment. One of the two runs used a clean temporary copy of the new source and the same parent installation.

```sh
ulimit -s 65520
python3 -B replay_residual.py
```

See each supplement's README for its own replay commands.
