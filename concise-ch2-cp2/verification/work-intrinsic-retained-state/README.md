# What freezes under exact return?

[History.joint](HistoryReturn.lean#L69) uses one hypothesis, the existing whole comparison condition on \(K\). [Euclid.history](HistoryModel.lean#L26) instantiates the result on the constructed countable complex example without any hypothesis. No cooling law, fixed energy, minimum response, external length, list of four families or Archimedean premise enters the joint theorem.

**At any fixed reciprocal mark, the part of the table that can ever meet the response test eventually stops growing. The exact table still gains a comparison at every step.** The scale required to resolve everything at a given stage can be calculated from subsequent entries of that same table.

## The state being tested

Start with the recovered origin \(S_0=\{o\}\). In one step keep all previous labels and add all comparison outputs

\[
S_{n+1}=S_n\cup\{z:\exists x,y\in S_n,\ K(x,y,z)\}.
\]

A relationship in the state is a true triple with all three labels present. An exact reply agrees with the earlier table on every old triple. The [previous expansion theorem](../work-intrinsic-return-energy/ReleaseReturn.lean#L23) applies to every nonempty finite batch. The quantitative results here concern this particular exhaustive iteration from the origin. A stage counts applications of a relation. Its duration in physical time is unspecified.

The [growth proof](HistoryGrowth.lean) includes comparisons between different labels. It proves that these stages are finite, that their points are recovered natural marks, and that any point appearing for the first time at step \(n+1\) exceeds the numeral \(n\). Repeating the diagonal of a largest label produces the next largest label.

## A fixed resolution and a moving maximum

On the marked ray write \(D(x)=K(x,x)=(1+x^2)^3\). The [temperature calculation](../work-intrinsic-temperature-return/README.md) gives \(D(x)^i w^j=1\) for represented relative responses, with \(T=j/(2i)\). The algebraic shell decay test is \(j<i\) for positive \(i,j\). Its boundary \(j=i\) is used only for the closed bound. Nothing requires a normalized continuous equilibrium there.

[Visible](HistoryResolution.lean) asks whether **some** represented \(0<T\le 1/2\) gives \(mw\ge1\) for a recovered mark \(m\). For positive \(m\) this is a test at resolution \(1/m\), measured relative to the origin. Every mark is tested. No mark is designated as a minimum. The test also permits choosing different parameters at different points. The restriction therefore applies in particular at any single permitted temperature.

[visible_iff](HistoryExact.lean#L26) proves

\[
\operatorname{Visible}(m,x)\quad\Longleftrightarrow\quad D(x)\le m.
\]

For the forward implication, \(D(x)w\le 1\le mw\) and \(w>0\) permit cancellation. For the converse the ceiling gives \(w=1/D(x)\). [stationary](HistoryResolution.lean#L57) proves that if \(m\) is numeral \(k\), every triple whose three labels pass this test at a later stage was already present by stage \(k\). This bound need not be optimal. Retuning can change the readings of old points. It cannot make a genuinely new triple pass the fixed test once the bound has been reached. Testing the result label alone would miss new relationships returning old values. [recover_stage](HistoryResolution.lean) also proves that each finite stage is fully visible at some mark.

Let \(x_n=\max S_n\). Write \(d=D(x_n)=x_{n+1}\) and \(h=D(d)=x_{n+2}\).

| Question for \(S_n\) | Answer proved from the same return law |
| --- | --- |
| Least \(m\) allowing the closed test on all points | \(d\) |
| Can any \(m\) already in \(S_n\) achieve it? | No, since \(x_n<d\). |
| For \(n\ge1\), can any \(m\in S_{n+1}\) suffice with \(j<i\)? | No. The response at \(x_n\) requires \(m>d\). |
| Least \(m\) at the specific temperature \(1/4\) | \(d^2\) |
| Does the next larger state \(S_{n+2}\) supply such a scale? | Yes. The actual new label \(h\) satisfies \(h\ge d^2\). |

[exact_scale](HistoryExact.lean#L67) proves the closed result and strict necessity. [two_steps](HistoryLag.lean#L64) proves the last three claims. Thus two steps are necessary and sufficient to **find some returned label** that resolves the original nontrivial stage at **some** strictly admissible reading. The least arithmetic scale need not itself be a returned label. At stage zero the origin has weight one at all reciprocal temperatures.

For example, \(S_1=\{0,1\}\) and \(S_2=\{0,1,8\}\). At the ceiling, \(8\cdot(1/8)=1\). Below it the response at \(1\) falls strictly below \(1/8\). At \(T=1/4\) it is \(1/64\). No label in \(S_2\) is large enough to bring it up to one. The next state \(S_3\) contains \(K(8,8)=65^3=274625\) and also the mixed output \(K(1,8)=9^3=729\). Either suffices in this example. The general proof uses the largest label and makes no claim that it is the first in numerical order that works.

## Total response and the limiting state

The first test above needs no counting rule. For a second check, count each distinct label once, regardless of how many pairs yield it. Write \(Z_n=\sum_{x\in S_n} w(x)\). [Mass](HistoryMass.lean) scans recovered numerals and proves that extending a complete scan leaves the result unchanged. [split_later](HistorySplit.lean) proves exact addition of the old sum and all later contributions.

For each positive mark \(x\), the cubic gives \(D(x)\ge4x(x+1)\). Together with \(wD(x)\le1\) this gives the [telescoping bound](HistoryTelescope.lean)

\[
\frac1{x+1}+4w(x)\le\frac1x.
\]

The summation proof uses the weaker coefficient one. Every new label after stage \(n\) is strictly above \(n\). Consequently [tail_bound](HistoryStages.lean#L58) applies even to a block extending arbitrarily far into the future, whenever those responses are represented and summed. For the reciprocal temperatures \(T=1/(2i)\), \(i\ge1\), the weights and sums exist uniquely. At fixed \(i\), [remaining](HistoryTotal.lean#L89) and [bounded_history](HistoryTotal.lean#L103) give

\[
1\le Z_n<2,\qquad 0<Z_j-Z_n<\frac1{n+1}\quad(j>n).
\]

These are finite inequalities in the recovered order. They do not presuppose completeness or an infinite sum. Every old point retains more than half of its relative weight after this normalization. At \(T=1/4\), the label \(e=1\) belongs to every \(S_n\) for \(n\ge1\) and its normalized share exceeds \(1/128\), by [calibration](HistoryNormal.lean#L66). A growing history can therefore have arbitrarily weak new contributions and a persistent nonzero response away from the origin at the same time.

For a numerical illustration, at \(T=1/4\) stages two and three give the same rounded binary64 total, approximately \(1.0156250000132592\). The exact increase is \(D(729)^{-2}+D(274625)^{-2}>0\). Finite precision can conceal an increase that the comparison test still records.

The [continuous canonical family in the thermodynamics paper](../../../papers/thermodynamics/tex/main.tex#L1012) has its own measure. Counting marks here is a separate mathematical test. It does not furnish that measure, a thermodynamic entropy calculation or physical dynamics.

For a represented schedule \(T_n=B_n/(2A_n)\) in the closed range with a response at the unit, [marked_cooling_iff](HistoryCooling.lean#L113) characterizes uniform disappearance of responses on the positive marks. This occurs exactly when for each natural \(k\), eventually \(kB_n\le A_n\). The schedule is quantified in that characterization only. The joint theorem uses none. At the cold limit the surviving support cannot reproduce the diagonal of any nonempty state. This is consistent with the [unattainability remark](../../../papers/thermodynamics/tex/main.tex#L1028).

## Proof scope and verification

The full statement is in [Continues](HistoryReturn.lean#L27). Its six new definitions are ordinary predicates. Four describe finite sums and stages, one defines the resolution test, and one groups the conclusions. The [inventory](Declarations.md) links every definition and theorem to its source. [history-audit.json](history-audit.json) supplies the elaborated types, local dependencies, ownership, transitive terms and empty axiom lists.

- The only abstract input to [joint](HistoryReturn.lean#L69) is `WholeComparison K`. The theorem does not assume its marks, a field, a schedule or a positive minimum response. The earlier characterization of exact expansion is in [ReleaseReturn](../work-intrinsic-return-energy/ReleaseReturn.lean). The stages use a specified origin and exhaustive comparison update. No uniqueness of the physical history follows.
- The constructed [complex and ground examples](HistoryModel.lean) satisfy the joint result. The real example fails phase matching. The response calculation alone does not select the complex plane, the compact dual, a starting energy or a physical unit. Connecting full recovery of a table to a particular physical response threshold remains open.
- The abstract dependency closure has 3,060 declarations before the kernel regenerates additional recursors. The combined archive also contains the models. The checks exclude Mathlib, the historical four-family search, energy-ledger laws, admitted proofs, Lean's three standard axioms and unsafe proof dependencies. No axiom declarations occur in the replay. The trust boundary includes Lean's type theory and kernel implementation.
- The combined archive checks 4,728 declarations including 3,314 proofs in a fresh environment with zero imports and trust level zero. The checker records each proof on the constructed table, the countable complex table and universally under `WholeComparison`. [Release.record](../work-intrinsic-return-energy/ReleaseReturn.lean#L81) takes an existing proof of the proposition. Membership therefore does not generate that proof from the table or eliminate a premise used to prove it.
- A full clean rebuild checks all 60 new theorems and six definitions in 14 modules, then compares the proof archive and report byte for byte. The negative test replaces the proof of `History.joint` with `Prop` in memory and checks for rejection of that particular declaration.

Run either command in this directory with Python 3 and Lean 4.29.1. The first runs the standalone checker using the pinned Lean binary and compressed proof terms. Set `CONTACT_LEAN_ROOT` if the exact compiler is located elsewhere. The second requires the local, previously checked predecessor builds beside this directory.

```sh
python3 -B replay.py
python3 -B check.py
```
