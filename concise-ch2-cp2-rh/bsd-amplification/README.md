# What do the signed totals already fix?

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** On the same equation and at the same depth, the signed totals recover the multiplier used in the growth test. Even after fixing an independent selection, one can test growth on a progression where **every chosen sign occurs modulo an earlier prime and none occurs at a prime larger than the endpoint**. This separates two ways a point can be present in the calculation.

[The locked theorem](BAmReturn.lean#L139) constructs [BAmResult](BAmReturn.lean#L24) from the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The result includes [BOrResult](../bsd-ordinates/BOrReturn.lean#L24). [The closed instance](BAmModel.lean#L21) uses the same theorem. The only new definitions are a relation among four observed second differences, [BAmReading](BAmReading.lean#L22), and the public statement. No premise about a lattice, a projection or a common rank enters the proof.

## What was fixed before this calculation?

The two readings start at [BUError](../bsd-general/BUGrid.lean#L18), the difference $x^3+Ax+B-y^2$. The question already specifies [closure under lines](../bsd-general/BULine.lean#L44) and [the eventual square comparison](../bsd-order/BOThin.lean#L20). Those choices enter in the statement of the problem. The datum supplies the operations. This proof makes no claim that these are the only two questions one can ask about them.

Fix $A,B$ and a live mask $h$. [bu_mask](../bsd-general/BUMask.lean) fixes that mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) supplies the coefficient $F$ and all its divisor passes. [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) compares competing normalized rows on the same prime observations. In particular we cannot adjust individual coefficients to fit selected points. [BUFree](../bsd-general/BUSpan.lean) tests each enlargement over the preceding **updated** span. A list of different positions alone does not pass this test.

## Recover the multiplier from one total

Write $H=D^jF$ for the row being tested, $P(c)$ for its first sum and $T(c)$ for its double sum. Write $J(t)$ for the second difference of $T$ at $t$. The mask always omits $2$. For every retained prime $p$, [bam_column](BAmColumn.lean#L23) and [bam_reading](BAmReading.lean#L42) give

$$
J(2)=j,\quad r=J(4)=j(j+1)/2,\quad J(p)-J(2)=F(p),
$$
$$
g=(J(p)-J(2))J(p)-J(p^2),\qquad g+r=p.
$$

This works at every depth, including zero. [BAmReading](BAmReading.lean#L22) uses the four jumps and the arithmetic relations. It takes no expected value for the depth or for the difference $g$. The equivalence in [bam_reading](BAmReading.lean#L42) proves existence and fixes both outputs up to row agreement. For small primes $g$ can be negative. All bounds on it use a signed box.

At a cell with predecessor $n=pc+a$, $0\le a<p$, write
$$
A_p(n)=\sum_{1\le pj'\le n}(n+1-pj')H(j').
$$
A [remaining observation](../bsd-ordinates/BOrLoss.lean#L22) keeps the cell, its actual count and index loss, and the jumps of the two consecutive layers on the same grid. For any fixed residue class $c\equiv a_0\bmod m_0$, $m_0>0$, [bam_test](BAmTest.lean#L24) proves that fading at depth $j$ is equivalent to the following condition.

> For every positive $k$, at every sufficiently large positive $c$ in this class, there is one remaining observation with $k|g A_p(n)|\le n^2$. Recover $g$ from $T$ at this same $p$.

[bam_adjust](BAmAdjust.lean#L21) controls $r A_p(n)$ since $r$ stays fixed at the chosen depth. [bam_along](BAmAlong.lean#L22) uses the [bounded gaps argument](../bsd-collisions/BCvGaps.lean#L128) to recover the full tail. At depth zero the empty list suffices. For $j=i+1$ the same criterion works with the actual earlier list of length $i$ and $H=D(D^iF)$.

## Where do the fixed signs occur?

[bam_joint](BAmJoint.lean#L25) uses [bor_direction](../bsd-ordinates/BOrDirection.lean#L22) to keep the earlier selection, the free extension and both signs together. The two new cells share the same abscissa, have different indices and give complementary ordinates at almost every prime. [bam_pair](BAmPair.lean#L33) bounds the allowable multiplier $z$ satisfying $zc\le p$ by one constant on both signs. The point is fixed before the cutoffs and the primes vary.

[bam_list](BAmList.lean#L23) works for any finite list. It gives a single progression for the entire list with modulus divisible by the mask. For each mark $(x,y)$ there are two distinct retained primes $q_1,q_2$ dividing that modulus, fixed before $c$ varies. At every sufficiently large $c$ in the progression,

* $q_1^2,q_2^2\le c$, so the four prime and square positions are already inside the prefix through $c$.
* $y\equiv c\bmod q_1$ and $-y\equiv c\bmod q_2$. Here $c$ is a congruence representative. Its least residue gives the grid ordinate.
* No prime $p>c$ represents either sign by $c$.

To see the third statement, clear $y$ by $d>0$ with $dy=u$ integral. Choose $q\ge 2d$ fresh and impose $y\equiv c\bmod q$. For $q\le c<p$ a second agreement would give
$$
pq\mid (dc-u),\qquad |dc-u|\le 2dc\le qc<pq.
$$
Then $c=y$, excluded past a fixed cutoff. [bam_gap_two](BAmGap.lean#L44) proves this signed calculation. [bam_refine](BAmClass.lean#L38) uses the earlier count remainder theorem to preserve all previous congruences when adding a sign. Applying it twice at each step proves the simultaneous claim.

For example, on $y^2=x^3+5x$, take $(1/4,9/8)$. The class $c\equiv101\bmod323$ meets the two signs at $17$ and $19$. At $c=424$, both squares fit and
$$
8c-9=17\cdot199,\qquad 8c+9=19\cdot179.
$$
Neither gap has a prime divisor above $424$. The example shows the two congruences alone. One can refine the period by the mask without losing them. [readings.py](readings.py) checks 20 such endpoints, 306 jump identities and 45,198 pairs of scans. These are finite checks.

## Can the earlier primes settle the growth question?

There is an immediate application of the [finite omission theorem](../bsd-omission/BETheory.lean#L37). Take its $t$ to be the fixed progression modulus $m$ supplied by [bam_list](BAmList.lean#L23), so the enlarged mask is $mh$. Every chosen earlier prime divides $m$. All of them can therefore be omitted together while preserving fading at **every** depth. The coefficient rows can change under this operation. The conclusion concerns the truth value of the original growth test. It gives no comparison for omissions growing with the endpoint.

The [review of the checked graph](../verification/bsd-amplification/review.txt) finds 122 statements or definitions reaching both `BUIndependent` and `BOThin`. Following definitions and removing enclosing statements leaves eight definitions and five theorem statements. Here are the five theorems and the role of the comparison in each.

| Theorem | What the conjunction gives |
| --- | --- |
| [bcn_pick](../bsd-center/BCnMark.lean#L57) | An independent selection supplies marked observations. |
| [bsp_pick](../bsd-spacing/BSpSame.lean#L80) | A test on a marked column uses later fading as an input. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | One can test the same growth condition on selected endpoints. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L40) | Simultaneous tests over all positive depths characterize the first direction. |
| [bam_joint](BAmJoint.lean#L25) | The same selection admits both signs at earlier primes and a full growth criterion on the same progression. |

All ten theorem statements mentioning `BUBSD` directly compare it to another proposition by equivalence. The graph locates statements to read. It cannot decide whether some combination entails a new theorem.

## What the estimates do and do not prove

The [exact balance](../bsd-ordinates/BOrBalance.lean#L21) is $A_p(n)=pT(c)-(p-a-1)P(c)$. If $m=qc+b$, comparison at the same $c$ gives
$$
q A_p(n)-p A_q(m)=[q(a+1)-p(b+1)] P(c).
$$
Thus comparing two spacings cancels the very $T(c)$ whose growth we need. [bam_cross](BAmCross.lean#L22) proves the uniform bound $k|q A_p(n)-p A_q(m)|\le nm$ eventually, using [the first sum bound](../bsd-collisions/BCvFirst.lean#L69). The comparison works even at composite spacings.

[bam_gain](BAmGain.lean#L21) proves $kz|A_p(n)|\le n^2$ uniformly when $zc\le p$. [bam_access](BAmAccess.lean#L21) allows any prescribed $z$ after $c$ is given by finding a sufficiently large remaining prime. The choice of that prime depends on $z$. Substituting $z=p$ would require $pc\le p$ and cannot work for $c>1$.

The [joint statement](BAmJoint.lean#L25) contains an **equivalence** between fading and the weighted bound on the chosen progression. Its proof supplies this equivalence in the presence of an independent selection. It does not prove the bound from the selection. In the reverse direction the explicit free extension is what supplies independence. The result rules out an identification using literal coverage by finitely many fixed signs at larger primes. It leaves open the effects of the whole closed family.

[bu_step](../bsd-general/BUClaim.lean#L37) states the remaining obligations. Establish the double sum bound at depth zero. Then show that at each successor depth this bound holds exactly when a chain at the preceding depth admits a free extension. Both must hold on every allowed equation without extra hypotheses.

## Verification

From the compact-dual directory run

```sh
python3 -B bsd-amplification/check_amplification.py --build
python3 -B bsd-amplification/check_amplification.py --replay
python3 -B bsd-amplification/check_amplification.py --inventory
python3 -B bsd-amplification/test_amplification.py -v
python3 -B bsd-amplification/review_amplification.py
python3 -B bsd-amplification/readings.py
```

The first two commands use the shared Lean guard. The [fresh replay](../verification/bsd-amplification/replay.txt) checked the three original binder domains, replayed 10,482 declarations including 8,250 theorems in an empty kernel and rejected a corrupted proof. The guard discarded 26 outputs after process stops and retried successfully. The [inventory](../verification/bsd-amplification/summary.json) records 7,230 declarations with 5,809 theorems in the general proof, excluding Lean natural numbers and the field model. The new package contributes 23 theorems and two definitions. The inherited 82 host declarations, 14 project primitives, generated recursors and reliance on the Lean kernel remain visible. The concrete model is separate.

The [tests](../verification/bsd-amplification/tests.txt) include changing the locked input, removing a supplier, deleting a required statement component, and introducing a forbidden dependency. The original three datum files also matched commit `4fe8bb34e` byte for byte. The datum-lock and thermodynamics checks passed, including 7 and 134 tests respectively.
