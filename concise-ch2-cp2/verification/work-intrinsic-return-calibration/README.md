# Repeating a measurement at fresh points

[Table test](ReturnCalTest.lean#L38) · [Equivalent return datum](ReturnCalReturn.lean#L63) · [Fixed reading through all evaluations](ReturnCalHistory.lean#L53) · [Three models](ReturnCalModels.lean#L36) · [Inventory](calibration-inventory.md)

## What stays fixed

An evaluation of the state gives a comparison table \(K(x,y,t)\). A label \(t\) is another point, so it can be compared again. Write \(K(x,y)=t\) for a cell. Within the recovered geometry, \(o\) is the point with constant row \(K(o,x)=e\), and \(e\) is the unit. The previous [diagonal development](ReturnDiagonal.zip) shows that once incidence is matched between admissible evaluations, exact transport of the entire comparison table is equivalent to matching the unit. The diagonal spread and the quadrance of every incident pair read that unit.

There are two questions here. Does a reading persist on the old points? Can the same reading be realized at a fresh point? The first follows from exact reproduction. The second is a way to recognize the stronger return datum that was already in the project.

For a given \(x\ne o\), call \(y\) a witness with label \(t\) if

\[
 K(y,x)=K(y,y)=t,\qquad q(o,y)=q(y,x).
\]

Here \(q\) is the recovered compact quadrance. The point \(y\) is on a bisector. There is no collinearity condition. [Equal spreads give the same test](ReturnCalMeasure.lean#L36), since spread in this development is normalized overlap and the two readings sum to \(e\).

[The history theorem](ReturnCalHistory.lean#L53) proves that the earlier strong datum on \(\mathrm{Links}(K)\) is equivalent to the following statement, for a table with the geometric return \(\mathrm{ReturnsAt}(K,e,f,o)\).

> For each \(x\ne o\), fix a label \(t\) and a quadrance \(q\). For every finite history of points, one can find a point \(y\) whose incidence row is different from all their rows. In every finite succession of full replies, \(K(y,x)=K(y,y)=t\) and both legs still have quadrance \(q\).

The quantifier order matters. Both numbers are fixed before the history is specified. The witness is chosen before the replies. [The label](ReturnCalLabel.lean#L60) and [the quadrance](ReturnCalMeasure.lean#L68) are unique for a given endpoint whenever a witness exists. A fresh point means a newly observed row in this geometry. No change of the carrier, elapsed time or physical length scale is asserted.

## The short sentence

For a table with whole comparison, the following [single first-order sentence](ReturnCalTest.lean#L38) is equivalent to the history theorem. It uses the table and equality alone.

\[
\begin{aligned}
\exists o,e\quad &(\forall x,\ K(o,x)=e)\ \land\\
&\forall x,d,a,b,\quad K(x,x)=d\ \land\ x\ne o\ \Longrightarrow\\
&\qquad\exists y,t,u,\quad y\ne a\ \land\ y\ne b\ \land\\
&\qquad\qquad K(y,x)=K(y,y)=t\ \land\ K(t,t)=K(d,e)=u .
\end{aligned}
\]

The points \(a,b\) can coincide. The last two cells [recognize the metric equality](ReturnCalLabel.lean#L50). See the [expanded input](calibration-inputs.md). Only two abbreviations are new in the intrinsic sources, `ca_leg` and `ca_sentence`.

The geometric scope can be checked directly in [the unmarked and marked equivalences](ReturnCalReturn.lean#L52).

```lean
Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ca_sentence K

Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔
  dg_base Q e o ∧ ca_sentence (Dual Q e true)
```

Here \(\mathrm{dg\_base}(Q,e,o)\) is equivalent to \(\exists f,\mathrm{Start}(Q,e,f,o)\). Thinness rules out provably different names with identical rows. Whole comparison and the geometric base have substantive content. The new proof introduces no postulate about branching or heat. It characterizes precisely when the original stronger condition holds on that base.

## Why two old points suffice

* [One witness at \(x\)](ReturnCalPoint.lean#L35) is equivalent to the project's response \(\exists w,\mathrm{Temperature.Response}(K,e,f,x,3,2,w)\). In scalar notation this asks for a represented norm \(w\) with \(d^3w^2=1\) where \(d=K(x,x)\). At \(x\ne o\), [avoiding any one old point](ReturnCalBranch.lean#L37) costs exactly the same.
* [A third witness at the unit](ReturnCalCount.lean#L66) forces a nontrivial scalar involution. In the fixed case the common reading determines the first coordinate and the square of the second, leaving at most two rows. Once every endpoint admits a witness, [three at the unit](ReturnCalBranch.lean#L46) are equivalent to the earlier operator test and the strong return. Both constraints enter the proof.
* In the converse, the [constructed circle of witnesses](ReturnCalFamily.lean#L38) has nonzero second-coordinate norm. The available phase rotations [avoid every finite list of prior rows](ReturnCalFresh.lean#L78). The [transport proof](ReturnCalEscape.lean#L59) handles endpoints off the reference axis.

For the calculation, write \(H_x=1+h(x,x)\) for the compact diagonal before cubing. The first two cells imply \(\lvert 1+h(y,x)\rvert^2=H_y^2\). The [proof](ReturnCalMetric.lean#L69) pairs each candidate with its adjoint before using injectivity on fixed scalars. It never cancels a cube on arbitrary scalars. The spreads are therefore \(1/H_y\) and \(H_y/H_x\). Equality gives \(H_y^2=H_x\).

Conversely, orient the endpoint as \((x,0)\), put \(n=xx^\dagger\), and take the represented root \(b^2=1+n\). Writing \(m=b-1\) gives \(n=m(1+b)\). Solve \(a x^\dagger=m\). The [radius identity](ReturnCalRadius.lean#L52) gives \(aa^\dagger+b\,aa^\dagger=m\), so any \((a,c)\) with \(cc^\dagger=b\,aa^\dagger\) works. Opposite second coordinates suffice to avoid one point.

## Examples and limits

All three [existence proofs](ReturnCalModels.lean) are closed. Each model has a unique unit across its evaluations and both signed tables.

| Case | Witnesses at the unit | Other properties |
|---|---|---|
| [Missing response](ReturnCalModels.lean#L36) | None | Ordered products exist and ordinary finite extension continues |
| [Fixed involution](ReturnCalModels.lean#L52) | Exactly two observable rows | Every live endpoint can avoid any one point |
| [Strong return](ReturnCalModels.lean#L66) | Can avoid every finite history | Both operator and thermal tests hold |

[The products](ReturnCalSolution.lean#L37) have a common phase across directions. On both forms the square of the boost is self-adjoint and the ordered compact product is skew-adjoint. They commute, and the square of one is the negative of the square of the other. [The recording theorem](ReturnCalSolution.lean#L59) recovers the chart, point logic, equivalences and recording rule at every finite depth.

The first example limits what follows from a consistent unit and ordinary extension alone. No classification by four families is used. The proof does not establish uniqueness of the completed complex field, the global dual pair or a physical energy cycle. Recording a proposition uses a proof of it. It does not turn a premise into an unconditional theorem.

## Verification

[Replay log](calibration-replay.log) · [Dependency audit](calibration-audit.json) · [Proof input](calibration-input.txt) · [Historical ledger](calibration-history.json)

Two Lean 4.29.1 runs on the same installation produced identical inputs, logs and audit reports. One used a fresh directory containing just the package sources, checks and pinned parent. Each replay submitted 7,676 declarations including 5,765 proofs. With 90 generated recursors the kernel checked 7,766 declarations at trust level zero starting from an empty environment. It rejected a corrupted proof and verified the proof-recording checks. All 44 new theorems and both new definitions have empty axiom lists.

The intrinsic replay excludes Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `Quot.sound` and `propext`. The 43 abstract declarations and their dependencies also exclude the constructed field models. The short sentence unfolds to one project definition plus nine Lean declarations for elementary logic and equality. The elaboration and the audit program use the installed Lean toolchain. The result is relative to Lean's type theory.

The separate historical ledger remains at 4,908 of 7,343 statements. Of the 2,435 outstanding, 2,271 have unresolved type dependencies, 153 are filtered helpers, nine are open repairs and two are search statements.

* [Historical logic](legacy/README.md) reduces a group of 172 earlier statements to detecting a change of names and literal tests. Its separate standard comparison uses all three standard axioms.
* [Historical signatures](types/README.md) reduces eight exact signatures to unique return after a write. Recovering the entire table from matching readings and separating the two stored constants remain open. Selected Mathlib and Drk declarations enter the historical comparisons.

The offline verification reads the saved reports and checks the inputs and hashes.

```sh
python3 -B check_calibration.py
```

To repeat the intrinsic kernel replay on the original installation with its compiled [parent paths](lean_path.txt), use

```sh
ulimit -s 65520
python3 -B replay_calibration.py
```
