# Kernel selection reduces to one self-adjoint line

[The main theorem](ReturnScalarSelection.lean#L58) compares two accepted solutions, possibly with different point types, different choices of unit, opposite input polarities or repeated point names. Each solution [supplies a presentation](ReturnScalarFrame.lean#L51) with an incidence \(Q\), origin \(o\) and frame \(e,f\). Use any such presentations.

In a presentation, take just the scalars fixed by the recovered adjoint,
\[
    S_Q = \{x : x^*=x\}.
\]
On \(S_Q\) retain the graph of addition and the restriction of the original incidence \(Q\). The [comparison test](ReturnScalarContact.lean#L47) asks for a relation \(T\) between the two fixed lines, total in both directions, such that for corresponding points
\[
  x+y=z\ \Longleftrightarrow\ x'+y'=z',
  \qquad Q(x,y)\ \Longleftrightarrow\ R(x',y').
\]
The two frames define the lines. The test does not require \(T(e,E)\), an explicit inverse operation, multiplication, a skew unit or a correspondence of the other points in the plane. [The input inventory](scalars-inputs.md) shows exactly how grid, adjoint and addition are defined by incidence.

**There exists such a line comparison if and only if there exists a total and onto correspondence carrying both signed kernel tables.** Carrying means preservation and reflection on every corresponding triple, including the value. [The incidence version](ReturnScalarSelection.lean#L71) also makes this equivalent to matching the original binary relations up to reversal of polarity.

## What remains open

[The universal equivalence](ReturnScalarSelection.lean#L79) reduces the claim that all accepted solutions form a single class to the claim that these fixed lines always match. It proves both implications. It does not prove either universal claim. A proof of line equivalence for arbitrary admissible inputs, or two admissible lines with a distinguishing invariant, is still needed. The fixed scalars have not been identified with the complete real numbers.

The assumptions defining a solution remain material. The comparison theorem uses the simultaneous return law to get skew units. The law is still to be justified from primitive physical reproduction. The two available signs of the skew unit are internal symmetries. Counting these signs alone cannot decide whether all solutions have equivalent fixed lines.

## Why a line suffices

### 1. The unit and multiplication

A [contact with a reflected point](ReturnScalarContact.lean#L74) on the self-adjoint line means
\[
          Q(x,-y)\quad\Longleftrightarrow\quad xy=1.
\]
Addition determines zero and reflection. Hence every admissible line comparison [preserves inverse pairs](ReturnScalarLine.lean#L45). The image \(u\) of the unit obeys \(u^2=1\). [A single global sign choice](ReturnScalarNormalize.lean#L109) gives a map sending unit to unit.

For \(x\) different from zero and one, [the proof of square preservation](ReturnScalarHua.lean#L46) uses
\[
 x^2=x-\left(\frac1x+\frac1{1-x}\right)^{-1}.
\]
It treats zero and one directly. [Polarization](ReturnScalarHua.lean#L163) recovers multiplication since \(2xy=(x+y)^2-x^2-y^2\) and doubling is cancellable. [The result](ReturnScalarLine.lean#L61) is that the given correspondence or its global negative preserves and reflects both arithmetic operations. [Single-valuedness and injectivity](ReturnScalarMaps.lean) also follow. This proves rigidity of comparisons between recovered structures. The argument may use the arithmetic laws already proved for each structure.

### 2. Exactly two scalar extensions

The simultaneous law supplies [a normalized skew-adjoint scalar](ReturnScalarPhase.lean#L45) \(i\) with \(i^*=-i\) and \(ii^*=1\). The two geometric presentations can choose their phases independently. In each presentation every scalar has unique coordinates \(a+ib\) with \(a,b\) self-adjoint.

Extend a fixed scalar isomorphism component by component. [Addition and multiplication](ReturnScalarLift.lean) commute with this operation. [The trace identity](ReturnScalarPhase.lean#L93) \(x+x^*=a+a\) forces [adjoint preservation](ReturnScalarExtend.lean). [The two-extension theorem](ReturnScalarOrientation.lean#L87) proves that the two opposite images of \(i\) give different extensions and exhaust the possibilities on scalars. It counts scalar maps over a fixed arithmetic isomorphism. There can be many transformations of the whole plane.

### 3. Incidence and the kernels

A grid gives two scalar coordinates for each point. [The edge equation](ReturnScalarPlane.lean#L46) reads
\[
       Q(x,y)\quad\Longleftrightarrow\quad
       1+x_1 y_1^*+x_2 y_2^*=0.
\]
An extension acts in both coordinates and [recovers an incidence correspondence](ReturnScalarRealize.lean#L48) agreeing with the given normalized map on the fixed line. The earlier kernel selection and transport theorems then apply. In the converse direction the compact incidence is read from the table, and the two units can be aligned before restricting the arithmetic to the fixed lines.

The [constructed example](ReturnScalarRecord.lean#L63) has a growing history eventually covering every finite batch. A [single symmetry of the full plane](ReturnScalarConjugation.lean#L77) acts by conjugation on its scalar axis, fixes every self-adjoint scalar, exchanges the skew units and carries the two kernels simultaneously. Applying this symmetry twice returns the original row. No invariance of the individual finite batches is claimed.

## Verification

[The inventory](scalars-inventory.md) lists 84 theorems and nine definitions in 17 modules. Their axiom lists are empty. [The replay](scalars-replay.log) checks 9,032 submitted declarations including 6,881 proofs, plus 102 generated recursors. All 9,134 were checked in an initially empty environment at trust level zero. A corrupted proof was rejected. The checked closure excludes Mathlib, opaque declarations, quotient primitives, placeholders, Classical.choice, propext and Quot.sound.

[The dependency audit](scalars-audit.json) includes these separately measured sets. Each number includes the named roots and their dependencies.

| Key | Count | Scope |
| --- | ---: | --- |
| `basis` | 21 | Self-adjoint line comparison, eight definitions and 13 logical constants |
| `plain` | 23 | Fixed scalar arithmetic comparison |
| `weak` | 23 | Scalar arithmetic and adjoint comparison |
| `chain` | 514 | Multiplication from unit, inverse pairs and addition |
| `readings` | 708 | Sign, comparison of the fixed lines, two extensions and their geometric realization with the phases given |
| `operators` | 7,136 | Phase existence, selection, universal equivalence, conjugation and recording |

The first set has no multiplication or inverse. The arithmetic and extension proofs use the two recovered frames and exclude the return law, solutions, and model construction from those dependency sets. The full comparison and closed example use earlier return results. The abstract proofs account for 7,149 declarations separately from the example.

[Finite recording](ReturnScalarRecord.lean#L46) includes the comparison theorem and the existence of a frame. Recording a proved implication leaves its hypotheses in the implication. All checks still use Lean's inference rules. The [historical ledger](scalars-history.json) retains the 4,908 of 7,343 entries previously accounted for, with 2,435 outstanding. These new theorems are counted separately.

Run the offline integrity and inventory checks with

~~~sh
python3 -B check_scalars.py
~~~

Fresh elaboration and kernel replay use the local Lean 4.29.1 toolchain and compiled predecessors listed in [lean_path.txt](lean_path.txt).

~~~sh
ulimit -s 65520
python3 -B replay_scalars.py
~~~
