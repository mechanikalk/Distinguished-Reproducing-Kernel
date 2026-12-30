# One selected equation and its finite Gram matrices

## What is unique

Start with the existing Lean proposition **Concise.ContactInput.datum Q**. The [selection theorem](RHShearClosure.lean#L25) quantifies over every proposed pair of tables. At every admissible unit, passing the original observation test is equivalent to agreeing entry by entry with two readings of one action. In the recovered scalar notation that action is

$$
a=(1+r)^3 b,\qquad r=\langle x,y\rangle .
$$

Take the unit for $b$ to obtain the compact value. Replace $x$ by its opposite and take the unit for $a$ to obtain the other value. With the unit written as $1$, the readings are

$$
K(x,y)=(1+r)^3,\qquad
L(x,y)=
\begin{cases}
(1-r)^{-3} & r\ne1,\\
0 & r=1.
\end{cases}
$$

The zero in this table is the formal blank at the pole. On the ball the reciprocal law applies. The [unit theorem](RHShearUnits.lean#L25) puts all admissible evaluating points in one symmetry orbit. At a fixed one, the test forces both proposed scales to be the unit and both degrees to be three, up to equality of rows. Changing which point names the unit can change the named tables. [The derivation](SHEAR.md) uses the contact product and sum on the input points.

## What the same solution gives

The [joint equivalence](packet/RHPacketClosure.lean#L73) recovers a unit, a blank and both selected tables together with the [following laws](packet/RHPacketClosure.lean#L27). They are proved before being recorded as members of the solution. The reverse implication uses the solution and its distinct axis. It does not infer the datum from positivity or trace identities alone. A [closed model](packet/RHPacketClosure.lean#L86) gives an instance and reads back the laws. The general proof does not use that instance.

### Positivity on the compact face

For any finite family of homogeneous lifts $Y_i$ write $F_{ij}=h_+(Y_i,Y_j)$ for the recovered compact form. For arbitrary scalar coefficients $c_i$ the [quadratic sum](packet/RHPacketPositive.lean#L51)

$$
\sum_{i,j}c_i\overline{c_j}\,G_{ij}
$$

exists, is nonnegative and is unique up to equality of rows. This holds for $G=F$ and for its entrywise cube, even with repeated or zero lifts. For nonzero lifts it also holds for the positively normalized matrix and its entrywise cube. On the affine lifts $(1,x_i)$, the raw cube is the selected compact kernel. The [proof by multiplication](packet/RHPacketCubic.lean#L40) applies the recovered coordinate decomposition three times.

### What singularity can establish

For either sign, put $A=\sum_i c_iY_i$ and let $S$ be the span. The form is linear in the first variable. The [left-kernel theorem](packet/RHPacketRadical.lean#L138) gives

$$
cG=0\quad\Longleftrightarrow\quad h(A,B)=0\ \text{for every } B\in S
$$

for the underlying Gram matrix $G_{ij}=h(Y_i,Y_j)$. A [nonzero radical witness](packet/RHPacketRadical.lean#L161) requires $A\ne0$. The distinction matters even on the selected solution.

Take [two labels for the same interior lift](packet/RHPacketInterior.lean#L53) $(1,0)$. Both Gram matrices consist entirely of ones, and both selected tables give the unit at the blank pair. The coefficients $(1,-1)$ are nonzero and annihilate either matrix. Yet their weighted lift vanishes and the span has zero radical. This corrects the inference from singularity alone in manuscript item 266. The example does not test every additional stability condition in the manuscript.

More generally, Lean uses $h_-((a,x),(a,x))=|a|^2-\langle x,x\rangle$, the opposite of the manuscript sign. An interior direction is positive in this convention. Suppose $P=(a,x)$ is interior and $V=(b,y)$ is orthogonal to it with nonnegative diagonal. If $b\ne0$, choose $m$ with $mb=-a$. Then $P+mV$ still has positive diagonal but zero first coordinate, a contradiction. If $b=0$, anisotropy forces $y=0$. This [exclusion](packet/RHPacketInertia.lean#L25) gives [one interior direction and no orthogonal pair of them](packet/RHPacketInterior.lean#L24) in any span containing an interior lift.

Consequently [the coefficient kernel consists exactly of the relations with zero lift](packet/RHPacketRadicalReturn.lean#L37) on the compact side, and also on the other side whenever the span contains an interior vector. In the remaining case, any nonzero radical determines [one normalized null direction](packet/RHPacketRadicalReturn.lean#L65) up to rows. The classification by all possible span dimensions remains partial.

### Counts and traces

The [formal series calculation](packet/RHPacketSeriesNode.lean#L129) enumerates $i+j=n$ once for each $i$ in the recovered segment. For either sign $d=\pm1$, the line, two-factor and three-factor coefficients are

$$
d^n,\qquad d^n(n+1),\qquad d^n\frac{(n+1)(n+2)}2 .
$$

The Cauchy products and linear denominator equations hold coefficient by coefficient. This uses finite sums. No analytic convergence result is needed or claimed.

For the [unit-diagonal Gram matrix of a triple](packet/RHPacketTrace.lean#L96) on either face, let $S$ be the sum of the three products of opposite directed edges and $\Xi$ the sum of the two oriented triangle products. The first three traces are

$$
\operatorname{tr}H=3,\quad\operatorname{tr}H^2=3+2S,\quad
\operatorname{tr}H^3=3+6S+3\Xi.
$$

Positive diagonals allow the construction of unit representatives. The trace calculation uses matrix products on this triple.

## Verification

The [new inventory](verification/packet/inventory.tsv) contains 64 theorems and 23 source definitions in 18 modules, plus three generated pattern match helpers. The [checker](audit/check_packet.py) verifies every older declaration and theorem binder against the [previous release](ROW.md). It checks the six direct results for the sole proposition input of the formal datum, tracks the generated helpers to their owners and rejects any theorem dependency in the new definitions.

The [joint replay](verification/packet/totals.json) checked 14,585 declarations including 11,558 theorem statements in a fresh trust-zero Lean kernel, with 89 additional generated recursors. There are no axiom declarations or Mathlib dependencies in this proof closure. The [premise inventory](verification/packet/occurrences.tsv) records 38,478 proposition inputs. Matching the two presentations supplies 13,272 occurrences, with [14 further inputs](verification/packet/direct.tsv) checked at specific applications. A recorded conditional theorem retains its hypotheses. The audit establishes the proof terms within Lean's logic.

The [historical inventory](verification/packet/claims.tsv) links 150 of 198 named assertions to internal results. Of the [nine new comparisons](scope/packet.tsv), seven give internal results, item 263 is partial and item 266 records a correction. The remaining 48 lack a mapping. These numbers measure comparison coverage. They do not certify the exact historical statements.

Check saved evidence and run the tests without starting Lean.

~~~sh
python3 -B audit/check_packet.py --inventory
python3 -B audit/test_packet.py
~~~

A fresh replay uses `python3 -B audit/check_packet.py` with the pinned Lean executable and one worker under the 9,536 MiB guard.
