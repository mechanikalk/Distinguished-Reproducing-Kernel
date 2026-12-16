# Two inequivalent solutions with the same return tests

**The present return law admits at least two inequivalent pairs of kernels.** Both have the selected cubic formulas. They disagree on a comparison involving a value that each model constructs from its own unit.

[The two examples](ReturnCubicLineCounter.lean#L46) and the [negations of the two universal claims](ReturnCubicLineCounter.lean#L55) are closed Lean theorems. The earlier comparison used Mathlib's real field for the second example. Here the two ground fields, their complexifications and their planes are constructed internally. No external field premise or classification of families occurs.

## What the histories show

Start at the unit in each case. In the [joint theorem](ReturnCubicLineRecord.lean#L65), each of two growing histories eventually covers every finite batch. Write \(d=e+e\) in the first history and \(t=E+E\) in the second. All operations are read from their respective incidences.

| Test | First history | Second history |
| --- | --- | --- |
| Full return law and both signed observations | Yes | Yes |
| Uniform unit, skew phase and every axial square root | Yes | Yes |
| Thermal response at \(3,2\) for every point and decay exactly for \(j<i\) | Yes | Yes |
| The doubled unit belongs to every sufficiently late state | Yes | Yes |
| A compact comparison returns the doubled unit | No | Yes |

The [checklist](ReturnCubicLineHistory.lean#L46) groups the properties proved on each example. The two histories can have different schedules and point names. Even after allowing a relation that is total in both directions, no such relation can preserve and reflect the entries of either signed table. Their self-adjoint lines cannot be matched by preserving and reflecting just addition and incidence either.

A [finite reading](ReturnCubicLineRange.lean#L47) requires the two inputs and their compact result to occur together in one state. [The range theorem](ReturnCubicLineRange.lean#L63) gives
\[
  d\text{ is read at some finite stage}\quad\Longleftrightarrow\quad
  \exists x,y,\quad x x=y,\quad y x=d.
\]
Thus requiring every scalar to be read would require every scalar to be a cube. [The first model](ReturnCubicLineRecord.lean#L48) rules out deriving that requirement from the current tests, even on scalars generated from the unit. Requiring all those readings would change the problem. No claim of uniqueness or analytic completeness follows from adjoining one cube root.

## Building the second model

The first ground field closes the rationals under nonnegative square roots. The previous replay proves the absence of a cube root of two there and after complexification. This package starts the second construction from \(\mathbb Q[r]\), with \(r^3=2\).

1. [Coordinates and products](ReturnCubicLineData.lean) use rational triples representing \(a+br+cr^2\). The cubic norm is \(a^3+2b^3+4c^3-6abc\). [Nonvanishing](ReturnCubicLineAlgebra.lean#L111) follows from the earlier rational descent. The adjugate divided by the norm gives the inverse of a nonzero element.
2. [Ordering](ReturnCubicLineCone.lean#L36) uses the sign of the norm. To check addition it suffices to check the shift by one. [The discriminant calculation](ReturnCubicLineDiscriminant.lean) controls a possible downward step of the depressed cubic using a square. [An explicit upper bound](ReturnCubicLineBound.lean) supplies the boundedness required by the ordered construction.
3. [Deciding squares](ReturnCubicLineRoot.lean#L47) uses the norm, trace and second elementary symmetric coefficient. If \(y^2=x\), write \(s=\operatorname{tr}(y)\), \(n=N(y)\), \(u=\operatorname{tr}(x)\) and \(v\) for that coefficient of \(x\). Then \(n^2=N(x)\) and
\[
 s^4-2us^2-8ns+u^2-4v=0.
\]
   Replacing \(y\) by \(-y\) lets the proof use whichever root of the norm its rational routine finds. The [finite search](ReturnCubicLineQuartic.lean#L26) clears denominators and uses [integrality](ReturnCubicLineQuarticDescent.lean#L70) and an [integer bound](ReturnCubicLineQuarticBound.lean#L59). For nonscalar \(x\), each candidate yields a trial root by the characteristic identity. Exact squaring verifies the trial. The proof treats scalar inputs separately. The search bound is finite and can be large.
4. [The initial field](ReturnCubicLineStart.lean#L17) feeds the [ordered tower](ReturnCubicLineTower.lean) with this square test. The union retains \(r\) and every element has either a square root or a square root of its negative. [The resulting second history](ReturnCubicLineSecond.lean#L69) uses the same geometric construction as the first.

The two-field distinction concerns the current algebraic return law. It leaves the analytic identification of the intended geometry and the derivation of all geometric tests from primitive reproduction unresolved. The algebraic unit does not determine a physical length in this result.

## Verification and remaining obligations

The [statement inventory](cubic-line-inventory.md) covers all 95 new theorems and 37 definitions in 20 modules. The [replay log](cubic-line-replay.log) shows empty axiom lists. Starting with an empty environment at trust level zero, Lean checked 9,094 submitted declarations including 6,897 proofs, plus 102 generated recursors, for 9,196 in total. A deliberately corrupted proof was rejected. The checked dependency closure excludes Mathlib, opaque declarations, quotient primitives, placeholders, Classical.choice, propext and Quot.sound.

The [dependency audit](cubic-line-audit.json) measures overlapping sets, each including the named roots and their dependencies. The [observation inventory](cubic-line-inputs.md) gives the full definition and the seven other declarations it uses.

| Key | Count | Scope |
| --- | ---: | --- |
| `basis` | 8 | Reading a value during a finite state |
| `plain` | 232 | The list of simultaneous history tests |
| `direct` | 6,688 | Seven general declarations excluding concrete field constructions |
| `weak` | 819 | Ordered cubic field including the square decision |
| `chain` | 1,047 | Cube root of two and square roots up to sign in the union |
| `readings` | 8,962 | Closed negations of both universal claims |
| `operators` | 8,979 | Joint histories, the missing reading and finite recording |

[Finite recording](ReturnCubicLineRecord.lean#L92) includes the history tests, the range equivalence, failure of universal selection and the recording rules. Recording an implication preserves its hypotheses. The kernel checks still use Lean's inference rules. The [historical ledger](cubic-line-history.json) retains 4,908 of 7,343 earlier statements. The 2,435 outstanding entries are separate from these new results.

Offline inventory and archive verification use

~~~sh
python3 -B check_cubic_line.py
~~~

Fresh elaboration and kernel replay use the local Lean 4.29.1 toolchain and compiled predecessors in [lean_path.txt](lean_path.txt).

~~~sh
ulimit -s 65520
python3 -B replay_cubic_line.py
~~~
