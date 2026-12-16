# Selection from three columns of the comparison table

[The main theorem](ProbeCriterion.lean#L37) quantifies over an arbitrary point
type X and operation F on X. Write K(x,y,z) for F(x,y) = z and P for the
incidence `Links K` read off the table. There is no input field, dimension
parameter, family enumeration or exhaustiveness theorem.

```lean
theorem intrinsic_criterion (F : X → X → X) :
    Tested F ↔ Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F)
```

[The test](ProbeCriterion.lean#L31) asks for **one common choice** of marks
e, f, o, i satisfying all four conditions below. The right side includes
recomputation of the table, readiness with relation-valued limits, and
agreement with every full reply. It also implies the tests.

| Input | What has to be shown |
| --- | --- |
| [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18) | A probe frame, orbit separation, thin incidence and a solution to the path equation |
| [HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34) | A value at (e,e) has a surveyed back-projection into the unit row |
| [OneReading](ProbeMirror.lean#L22) | An incidence bijection fixes e and f, moves some point and preserves the origin's quadrance reading at every axial point |
| [Restore at address 1](../work-intrinsic-decision/DecisionRepair.lean#L21) | Given the pencils, recover point ground for i, including finite drawings, unit steps and [point sequence tests](../work-native-joint-replay/NativeReplayPointTests.lean#L26) |

The [input traces](probes/Inputs.json) list each definition's dependencies.
The test uses 316 declarations including the syntax for all addresses of
`meaning`. The trace includes the drawing and sequence predicates. It contains
none of `Dual`, `Cube`, `CrossDual`, `ClosedTable`, `TableLimits`, `WholeComparison`,
`RealizesKernel` or `TwinRepresentative`. This checks the expressions used.
The semantic strength of grid restoration matters even with those names absent.

## Where selection enters

1. A function has a single value at the unit diagonal. The older
   [orbit selection proof](../work-native-orbit-return/NativeOrbitReturnSelection.lean#L63)
   now applies with the first two tests. The input table need not be given by a cubic.
2. [Row quadrance](../work-native-rechart/NativeRechartMeasure.lean#L35) is read
   from P. The [symmetry argument](ProbeMirror.lean#L44) uses this same reading
   at x and at the axial sum 1+x. Each axial point is fixed or sent to its
   adjoint. The sum law and a moved point force the adjoint throughout the
   grid. This yields the required twin action. Conversely, with grid restoration
   and the orbit source this action supplies the one-row test.
3. Grid restoration and that action yield the marked geometry. The three
   columns below then supply the remaining limits. No separately supplied
   crossing function, simultaneous evaluator for all drawings, or general
   endpoint axiom is an input.
4. [The recovered pair](ProbeCriterion.lean#L50) gives the compact cubic at
   every entry and constructs both signs. Both signed tables are closed.
   Exactly the compact sign passes whole comparison. The same theorem identifies
   addition, multiplication, quadrance and spread with the corresponding
   [incidence constructions](../work-intrinsic-crossing/README.md).
5. [Comparison across carriers](ProbeSharp.lean#L52) gives a relation total
   in both directions preserving and reflecting every table entry, with
   unique matches at actual outputs. It need not be a unique bijection
   on all names. An identification with the classical complex spaces
   CH² and CP² remains open.

## Why three columns work

[three_probes_suffice](ProbeTable.lean#L38) applies also to a ternary
relation satisfying `WholeComparison` with a marked `RealizesKernel` proof.
It constructs three negative axial probes. For each of these particular
columns it suffices to have a map reading its values. This is stronger data
than an existential value at each individual cell. For a supplied operation
F each map is simply x ↦ F(x,y).

* On the rational axis the probes −1/6, −1/4 and −5/18 implement
  t ↦ (1 − b t)³ with b respectively 1/6, 1/4 and 5/18. Each map
  reverses order on [0,1]. The three endpoint spans for [1/2,3/4]
  cover that interval. Their union may extend beyond it.
* The [finite search](ProbeSearch.lean) appends a digit whose endpoint
  span still brackets the target. For length n the span is at most
  2/(n+5). Thus [2(k+1) steps](ProbeWalk.lean#L61) give the required
  precision k. Only comparisons of natural numbers are needed. The
  unreduced fractions can grow very quickly under repeated cubing.
* [Evaluating a word](ProbeInterval.lean) just composes the three maps
  starting at a representative of 1/2. For a rapid stream of targets
  this supplies a genuine sequence of points. [Passing to a subsequence](ProbeEnd.lean)
  at indices (8(n+1))² allows the existing point limit rule to be applied,
  and the error estimates transfer the endpoint back to the stream.
* [Interval completeness](ProbeFull.lean#L67) suffices for all rapid Gaussian
  codes. Split real and imaginary numerators into positive and negative
  parts. With a common positive bound M from the first code, [pack](ProbePack.lean)
  each n/d as (2Md+n)/(4Md), using common indices (k+1)².
  Subtraction cancels the offsets, multiplication by 4M restores the scale,
  and the recovered imaginary unit restores the second component.
  [Limit arithmetic](ProbeCombine.lean) works on relations throughout.

This is the difference between a limit law for actual point sequences
and closure for arbitrary printed fast graphs. The first is still part of
the grid rule. The argument proves the second from the joint tests.

## Boundary and logical cost

[probe_boundary](ProbeEntry.lean#L72) is an unconditional theorem. The
[constructed field model](ProbeWitness.lean) supplies an actual compact
function and a reciprocal function with the prescribed zero convention.
They form a pair of partners. The compact graph has whole comparison and
central roots. The orbit, return and one-row symmetry conditions all hold
together at the displayed marks. For **every** i at those marks the grid
rule fails. The compact graph is not closed, hence it cannot pass all four
tests even at a different frame. The earlier [gap argument](../work-intrinsic-completion/README.md)
exhibits the missing fourth root of two. The example rules out dropping
grid restoration while retaining just the other tests, even with the two
actual operations and central roots.

[Testing implies WLPO](ProbeCriterion.lean#L69). For any Boolean sequence
v, either every value is false or it is impossible that every value is false.
This disjunction supplies no index in the second case. An unconditional
inhabitant of the full criterion would therefore also prove this principle.
The work leaves existence of such a model open.

[Readback](ProbeEntry.lean#L40) puts the tests, full closure, recovered
basis, grid rule, truth at every address and the assertion at every level
back into the tested table. The underlying [bit theorem](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L23)
says `VerifiedBit K P ↔ P` on an orbit source. A proof of an implication
records that implication with all its premises intact. Recording does
not establish those premises or justify Lean's kernel from within the table.

## Verification

Two clean builds of 23 mathematics modules produced identical audit reports
and proof files. The [theorem inventory](theorems.json) lists the statements
of all 139 local theorems, including generated helpers. The [audit](probes-audit.json)
also lists all 42 local definitions and the exact dependencies for each
replay. Forty definitions participate in the main proof. The other two
implement the example functions.

| Kernel replay | Submitted declarations | Proofs | Additional recursors |
| --- | ---: | ---: | ---: |
| Criterion | 10,979 | 7,976 | 233 |
| Three columns | 10,829 | 7,864 | 233 |
| Recorded boundary | 11,835 | 8,559 | 242 |
| All local mathematics | 12,010 | 8,702 | 243 |

Each replay starts with zero declarations, zero imports and trust level zero.
The proof dependency sets contain no axiom declarations. No Mathlib or Drk
module is imported. The source build uses a pinned predecessor that brings
37 [historical family modules](forbidden.txt) onto the import path. The
audit excludes every declaration owned by these modules from every replay.
The first two proofs also have no field model or earlier crossing module
dependency. The [scope comparison](probes/Scope.log) separately identifies
four historical theorems that use propext, Classical.choice and Quot.sound.

The combined replay then checks **two more proofs per dependency theorem**,
one recording its statement in the constructed incomplete table, the other
recording it in every whole realization, conditional on that realization.
The [standalone results](proofs/Probes.log) include these 17,404 additional
terms. The 26,106 proofs in that file comprise 8,702 mathematical proofs
and these two sets of receipts. The [criterion alone](proofs/Closure.log)
can be checked independently of the witness and receipts.

Run from this directory with the pinned Lean 4.29.1 toolchain.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The first command needs just the proofs directory and matching toolchain.
The checker itself imports Lean to call the kernel. Its replay environment
starts empty. Use only the locally produced, pinned binary proof files.
The second command checks the checkpoint, both build records and inherited
inputs. The third also runs the standalone rechecks, repeats the input
traces and creates another clean build. [Progress and limits](foundation-progress.json)
are recorded separately from the [checkpoint](checkpoint.json).
