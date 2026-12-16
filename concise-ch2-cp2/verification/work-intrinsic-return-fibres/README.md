# What growth and attainment force

[Main equivalence](ReturnFibreProgress.lean#L79) · [Quadrance test](ReturnFibreQuad.lean#L38) · [Skew scalar and products](ReturnFibreSkew.lean#L36) · [Finite successors](ReturnFibreBatch.lean#L38) · [Statement inventory](fibre-inventory.md)

## A test using measured quadrances

Use the project's returning compact chart with comparison table \(K\), origin \(o\), unit \(e\) and auxiliary axis mark \(f\). Write \(q\) for the compact quadrance recovered from \(K\), and \(1\) for its unit \(e\). For a live endpoint \(x\ne o\), consider all intermediate points \(y\). Set

\[
 q_0=q(o,x),\quad q_1=q(o,y),\quad q_2=q(y,x).
\]

Call \(y\) a split when it reproduces the original overlap in two steps. The [quadrance formula](ReturnFibreQuad.lean#L49) is

\[
 \boxed{q_1+q_2=q_0+q_1 q_2}
 \quad\longleftrightarrow\quad
 (1-q_1)(1-q_2)=1-q_0.
\]

To compare two splits, use the sum \(q_1+q_2\). The order \(b\preceq c\) means that \(b\) plus a represented squared magnitude equals \(c\). It is enough to use this partial order. No external ordering or real field is supplied. The [input expansion](fibre-inputs.md) shows the definitions behind the test.

**Progress** means that for any split and any finite list of past observations, there is another split whose sum is at least as large and whose incidence row differs from every row in the list. [Lean proves](ReturnFibreProgress.lean#L58) this equivalent to the spread version used in the proofs.

**Attainment** at \(x\) means that some split at \(x\) admits no strict increase. [The proof](ReturnFibreScore.lean#L37) makes such a split a global maximum. Every live endpoint has a split to begin with, even if there is no maximum.

On this base the [strong return sentence](ReturnFibreProgress.lean#L79) is precisely

\[
 \mathrm{ir\_datum}(\mathrm{Links}(K))
 \quad\longleftrightarrow\quad
 \mathrm{Progress}\ \land\ \forall x\ne o,\ \mathrm{Attainment}(x).
\]

This split rule is a mathematical interpretation of adding new relationships while preserving a measurement. The equivalence establishes what the rule means on the recovered geometry. No claim is made that preservation of old triples by itself requires the state to use this rule. The [marked version](ReturnFibreInvariant.lean#L73) still requires the base geometry, equivalent to the existence of the auxiliary mark satisfying `Start`. The previous [calibration package](ReturnCalibration.zip) gives the precise earlier hypotheses.

## What each part contributes

| Result on a returning chart | Equivalent condition |
|---|---|
| [Progress](ReturnFibreProgress.lean#L40) | Some ordered pair has different comparison labels in the two orders |
| [Progress in scalar form](ReturnFibreSkew.lean#L36) | There is a nonzero \(i\) with \(i^\dagger=-i\) |
| [Attainment at \(x\ne o\)](ReturnFibreOptimum.lean#L91) | A thermal response at \(x\) with indices \(3,2\) |
| [Normalized ordered products](ReturnFibreSkew.lean#L71) | For some nonzero skew scalar \(i\), its norm \(ii^\dagger\) equals \(1+h(x,x)\) at a live \(x\) admitting a maximum |
| [Full strong return](ReturnFibreSimultaneous.lean#L63) | At each live endpoint a maximizing split can avoid any two prescribed point names |

Here \(h\) is the recovered Hermitian pairing. [Matching a skew norm to a live height](ReturnFibreMatch.lean#L36) is already possible given progress. For the normalized products one matching height must also attain the maximum. The skew value can then be divided by its represented magnitude to obtain a phase squaring to \(-1\). Under the full condition the earlier self-adjoint boost square and skew-adjoint compact product are available in both forms.

### Why the maximum has equal legs

The spread in this project is the normalized overlap \(s=1-q\). Write \(t=s(o,x)\) and \(b,c\) for the two leg spreads. The old reading is preserved when \(bc=t\). Each leg lies between \(t\) and \(1\). [Conversely](ReturnFibreRealize.lean#L60), whenever \(b\) is a represented norm in this interval and \(bc=t\), there exists a point realizing both legs. This includes both boundary cases. The proof [constructs the point on the axis](ReturnFibreBuild.lean#L62) and transports it back.

Maximizing the quadrance sum is equivalent to minimizing \(b+c\). For unequal legs set
\[
 h_0=(b+c)/2,\qquad k=t/h_0.
\]
Then \(h_0k=t\), and
\[
 (b+c)-(h_0+k)=\frac{(b-c)^2}{2(b+c)}.
\]
The difference is strictly positive in the represented order. [The proof](ReturnFibreImprove.lean#L67) constructs an actual point realizing \(h_0,k\). Consequently every optimum has equal legs. [The converse](ReturnFibreOptimum.lean#L36) gives the global comparison with every competing split and characterizes equality. No square root is used to assert that a maximum exists.

Since \(s(o,y)=1/(1+h(y,y))\), an optimum forces \( (1+h(y,y))^2=1+h(x,x)\). This is precisely the root needed for the thermal response in the compact cubic model. In that model a response at indices \(3,2\) means a represented norm \(w\) satisfying \(d^3w^2=1\) for \(d=K(x,x)\). This is an algebraic response law. It supplies no physical temperature scale.

### Why growth detects skew symmetry

The [point with coordinates \((2,2)\)](ReturnFibreSeed.lean#L37) has diagonal height \(1+4+4=3^2\). Its response survives orientation onto the reference axis. Progress at an attained maximum has to keep the score unchanged. If every scalar were fixed under the involution, at this axial endpoint there would be at most two possible signs for the first coordinate expression and two for the second. [Choosing a new row beyond those possibilities](ReturnFibreAxis.lean#L112) detects an asymmetric comparison.

Conversely, given \(a\ne a^\dagger\), [the ratio](ReturnFibrePhase.lean#L39)
\[
 u_c=\frac{a+c}{a^\dagger+c},\qquad c=c^\dagger
\]
is unitary and distinct fixed parameters give distinct ratios. [Finite induction](ReturnFibreInfinite.lean#L36) advances the parameter by the common unit to avoid any finite collection of forbidden values. At a balanced split the construction rotates the remaining coordinate past the old rows. At an unbalanced split the arithmetic and harmonic means improve the score. [These two cases](ReturnFibreSustain.lean#L38) give progress without deciding whether the endpoint admits an optimum.

## Growth of the whole state

[One finite successor](ReturnFibreSimultaneous.lean#L38) suffices for all the old endpoints at once. It retains every old point and all comparison labels emitted by pairs of old points. Each old live endpoint receives an optimal intermediate outside this entire set of rows. Distinct old endpoints receive distinct new rows. Even a batch containing just the origin has a strict successor. The assignment is relational, and the result proves existence of each finite successor. It does not choose a unique time evolution.

[Each later exact evaluation](ReturnFibreInvariant.lean#L57) has the same unit and origin. It preserves the progress predicate and exactly which individual points maximize the score at each live endpoint. The [recording theorem](ReturnFibreRecord.lean#L37) writes the tests, recovered chart, point logic and recording rule at every finite depth. The rule records propositions already proved.

## Four closed examples

All four examples carry the same unit throughout their evaluations. They separate conditions that otherwise look similar.

| Constructed example | Continual progress | Normalized products | Maximum at every live endpoint |
|---|---|---|---|
| [Fixed involution](ReturnFibreModels.lean#L58) | No | No | Yes |
| [Skew direction without normalization](ReturnFibreTwist.lean#L36) | Yes | No | No |
| [Missing response at the unit](ReturnFibreModels.lean#L39) | Yes | Yes | No |
| [Full return](ReturnFibreModels.lean#L83) | Yes | Yes | Yes |

In the fixed case exactly two observable maximizing rows occur at the unit. In the third example every candidate there has a strictly better replacement [outside any finite history](ReturnFibreEscape.lean#L37), despite the [uniform bounds](ReturnFibreDescent.lean#L44) on the sums. A bound alone cannot supply the missing attainment. These results do not establish selection of a complete complex field, a global analytic space or a cosmological cycle.

## Verification and scope

[Kernel log](fibre-replay.log) · [Combined input](fibre-input.txt) · [Audit](fibre-audit.json) · [Historical ledger](fibre-history.json)

The package adds 74 theorems and six definitions. All 80 have empty Lean axiom lists. Two Lean 4.29.1 replays on the same installation, one in a clean copy of the package sources with the same pinned dependencies, produced byte-identical inputs, logs and audits. Each replay submitted 7,945 declarations including 5,985 proofs. With 93 generated recursors, 8,038 declarations checked in an empty kernel environment at trust level zero. A deliberately corrupted proof was rejected. The proof-recording checks covered all 5,985 proofs.

The abstract results have a separate dependency closure of 5,753 declarations. It excludes all four example proofs and field models. In particular, the [progress equivalence](ReturnFibreProgress.lean#L40) is independent of the stronger return sentence and normalized product criterion. The intrinsic closure uses no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. The checks concern proofs in Lean's type theory. The elaborator and audit program use the installed Lean toolchain.

The historical inventory remains at 4,908 of 7,343 statements. The 2,435 open items include 2,271 with unresolved type dependencies, 153 filtered helpers, nine repairs and two searches. The pinned [parent archive](ReturnCalibration.zip) retains the independent historical comparisons, some of which use Mathlib, Drk or standard axioms. These have no role in the intrinsic proof closure.

For offline verification of the package, including the archived parent and its historical checks, run

```sh
python3 -B check_fibre.py
```

A fresh kernel replay requires the Lean installation and compiled parent paths in [lean_path.txt](lean_path.txt).

```sh
ulimit -s 65520
python3 -B replay_fibre.py
```
