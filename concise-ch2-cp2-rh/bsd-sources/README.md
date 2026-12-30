# One line reading on the points selected by the graph

[bg_return](BGReturn.lean) proves a statement about the rational points of the member $Y^2=x^3+8$ selected in [the original comparison](../bsd/BSDCubic.lean). At the split $s=-3$ the prime trace has a simple zero. The same graph selects points on which **one answer determines every answer to the line rule**. No value at the anchor is prescribed.

## What to measure

Keep any of the realized prime orders. Shift both columns by any live axis row $d$, and divide the resulting area by $d$. Call that reading $D_z(d)$ at displacement $z$. The [change of area](../bsd-lines/BJChange.lean) satisfies

$$
D_{-3}(d)-D_{(x-1)^2}(d)=T(x)=(x-1)^2+3.
$$

Use only rational points where this difference is a rational square. The set contains $G=(2,4)$ and excludes $W=(-2,0)$. The formula above shows why the choice of $d$ makes no difference. The restriction to squares is the question being tested. Its significance comes from the separate [classification of tangent sources](BGExact.lean) below.

[BGRule](BGRule.lean) asks a predicate $J$ about any three points on the selected side. On a measured chord or finite tangent its answer at either ordinate over the third abscissa says whether its answers at the inputs agree. This is the earlier [line rule](../bsd-lines/BJRule.lean) restricted **at all three points**. There is no vertical rule, extension to the rest of the curve or condition at $W$.

Write $H(x)$ for the occurrence of $x$ as the third abscissa of some rational tangent. [bg_one](BGOne.lean) proves

$$
J(x,Y)\quad\Longleftrightarrow\quad H(x)\ \lor\ J(2,4)
$$

at every selected point. Both the everywhere positive answer and $H$ obey the rule. $H$ is true at $x=-7/4$ and false at $x=2$. Thus any reading with a negative answer agrees everywhere on this set with $H$. The proof does not assume that an arbitrary predicate is decidable. The assertion is about agreement on the specified points.

## Why the rule has this force

A tangent must give a positive answer at its output because its two inputs agree. The difficulty is that its input might be outside the selected set. [bg_exact](BGExact.lean) proves that **every** rational tangent output has precisely two source abscissa rows. Both signs of each ordinate occur. Exactly one of the two abscissas passes the square test.

For example, the tangents at $(1,\pm3)$ and $(2,\pm4)$ give $z=-7/4$. Their traces are respectively $3$ and $4$. The second input is available inside the selected set. The tangent at $(2,4)$ gives $(-7/4,-13/8)$. Reading the same line back as a chord makes either ordinate above $2$ an output. This [reverse test](BGReference.lean) forces agreement there even without a vertical rule.

The general argument uses the two points $(x,U),(y,V)$ on a line of slope $m$ through $W$. Put $r=x+2$ and $t=y+2$. The [anchor comparison](BGPair.lean) gives $rt=12$ and $r+t=m^2+6$. Given a tangent at the first point of slope $h$ and third abscissa $z$, its intercept at the anchor divided by $r$ gives a signed $u$. [bg_rate](BGRate.lean) and [bg_distance](BGExchange.lean) prove

$$
h+u=m,\qquad u^2=z+2,\qquad 2um=t-r.
$$

Exchanging the two points negates $u$, so their tangents give the same abscissa. Conversely, the [second square](../bsd-contact/README.md) for this output is the actual $m^2=2(z-1+B)$, where $B^2=T(z)$. The two signs of $B$ cannot both work. [bg_sign](BGSign.lean) proves this by order and cancellation. The sum and product of the distances are therefore fixed. [bg_only](BGUnique.lean) excludes any third source abscissa. The two signs and their distinctness follow in [bg_both](BGVertical.lean). Finally the square trace obeys the full line rule and rejects $W$, so it takes opposite values at the two sources.

Consequently $J$ accepts every $H$ on the selected side. If a selected point is outside $H$ and its abscissa differs from $2$, the [chord through G](BGLink.lean) reaches $H$ by the two earlier line readings. This forces the two inputs to agree. The same chord in reverse recovers the original abscissa. This proves the formula for $J$.

## How far generation follows

[BGClosed](BGClosed.lean) asks a different question. It only requires acceptance of the third abscissa when both inputs are accepted. There is no initial rule for changing row representatives. $W$ alone gives a closed family. With $W$ present, acceptance of $G$ is equivalent to acceptance of $(1,3)$. Together they force stability on point rows, and [every repeated tangent visit](BGVisit.lean) from $(1,3)$ is accepted. In particular the abscissas and their traces escape any prescribed internal finite list of rational rows.

[bg_cover](BGStep.lean) reduces coverage to the square side. Away from the row of $G$, [bg_step](BGStep.lean) gives a square-side source from which the target is recovered by a tangent and at most one more chord. The source is unique by abscissa for the chosen tangent output. The argument does not establish a decrease under iteration. The [proposed induction](../bsd-lines/GENERATION.md#a-decreasing-count) remains open. No induction or height premise occurs in the one-answer theorem.

The result concerns the line rule and the finite prime trace on one member. The identification of free rank and central analytic order in classical BSD remains separate. See [the comparison](../bsd/IDENTIFICATION.md).

## Verification

[check_sources.py](check_sources.py) pins the previous [line ledger](../verification/bsd-lines/summary.json) and uses the [shared checker](../bsd-points/check_points.py). It checks imports, supplier proofs, direct statement components and prohibited dependencies. In particular the rule tested on an arbitrary side is independent of the square and contact tests. [bg_model](BGModel.lean) applies the general theorem to the inherited closed witness.

~~~sh
python3 -B bsd-sources/check_sources.py --replay
python3 -B bsd-sources/check_sources.py --inventory
python3 -B bsd-sources/test_sources.py
~~~

The [coordinate tests](test_sources.py) reconstruct sources from the residual alone by solving first for $r+12/r$ and then for $r$. They compare 49 sample points and 12 tangent outputs with the independent second-square calculation. They also test both chord orientations and all 64 predicates on a six-point sample. These checks supply no input to Lean.

The [fresh replay](../verification/bsd-sources/replay.txt#L2334) built 469 modules including 20 in this package. All 41 new theorems and 11 definitions reported no axioms. The guard discarded the first output of BPEscape after object creation and its retry passed. All three input domains matched. The independent replay checked 4,473 declarations with 3,620 theorems without the field model or Lean natural numbers. With the closed witness the [kernel](../verification/bsd-sources/kernel.json.gz) replayed 7,725 declarations and checked 6,061 theorem statements. The checker rejected a corrupted public proof. The [inventory](../verification/bsd-sources/summary.json), all 17 package tests and the 259 previous regression tests passed. The earlier [host dependencies](../bsd/README.md#audit) still apply.
