# Measuring the whole finite trace

[Hilbert–Pólya plan](../hilbert-polya/README.md#the-hilbert–pólya-goal) · [Premise audit](PREMISES.md) · [Research list](../RESEARCH-TOPICS.md)

A [single midpoint observation](../hp-return/README.md) already identifies the zeros of the trace on a fixed finite order. What else can the **same graph** tell us? Before closing its ends, retain the two boundary readings. There are two experiments.

1. Start at position zero with incoming reading $q$, the endpoint of the order. Traverse the graph twice. At the join keep the position and subtract $c$ from the boundary reading. Ask whether the final position is zero and the outgoing reading is $-q^*$.
2. Use the unit in one slot at a time. Start at $(1,0)$ and read the final position $y_1$. Start at $(0,1)$ and read the outgoing boundary value $j_2$. Multiply their sum by $q$.

[The theorem](HQReturn.lean#L31) supplies an open graph for each nonempty order. At every displacement $d$ with square $z$, **exactly one row of $c$ passes the first experiment. It equals $q(y_1+j_2)$ in the second.** The two results equal the diagonal sum $\tau(z)$ of every set of columns representing this order. All equalities between points mean equality by comparison rows.

[Closing two copies of this graph](HQTwin.lean#L34) and observing their shared midpoint gives the earlier action. At $d=ih$, for aligned $h$, the accepted change is zero precisely when $h$ is an eigenvalue on its determined family. The comparison uses the same graph throughout. It does not assert that observing only the closed action suffices to measure every nonzero value.

## What a trial measures

[HQTrial](HQTrial.lean#L22) uses the existing graph with free ends and a scalar input. For the initial position $x$ and final position $y$, test the trial against every graph input, including tests away from the scalar axis. The two boundary values $h,j$ must account for the resulting readings. We write $(x,h)\to(y,j)$.

The [representation of these tests](HQTrial.lean#L32) is exact in both directions. [Every aligned input](HQTrial.lean#L46) has an actual trial. Thus the [two traversals](HQRead.lean#L30)

$$
(0,q)\longrightarrow(x,h),\qquad
(x,r)\longrightarrow(y,j),\qquad r+c=h
$$

can be performed for [every aligned $c$](HQValue.lean#L30). The test at the end uses the incoming endpoint and its adjoint. It contains no column, trace or eigenvalue.

## Why the second boundary matters

Write $(u,a)$ and $(v,g)$ for the two old columns. Their initial pairs are $(1,1)$ and $(0,1)$. The [first pass](../incidence-line/RHWeakDouble.lean#L26) gives $x=v$ and $h=g$ because $q$ is live. Write $v+b=r$. The [second pass](../incidence-line/RHWeakAction.lean#L72) now reads

$$
qy=vu+bv,\qquad qj=va+bg .
$$

The [oriented area](HQArea.lean#L19) is $m=ug-va=qq^*$, positive at every step. The two tests are therefore

$$
qy=v(u+b),\qquad qj+m=g(u+b).
$$

If both left sides vanish, [the right sides force $u+b=0$](HQArea.lean#L46), since $v=g=0$ would annihilate the area. Conversely $u+b=0$ suffices for both tests. This calculation includes $v=0$. No division by the midpoint occurs.

Now $v+b+c=g$, so $u+b=0$ is [equivalent](HQStop.lean#L32) to $c=u-v+g$, the old diagonal sum. [Every run](HQStop.lean#L66) with that input and change passes the same test. [Existence and uniqueness](HQValue.lean#L63) include every name of the selected row.

The [independent unit trials](HQUnits.lean#L34) give $qy_1+v=u$ and $qj_2=g$. Adding gives the very same $c$. This calculation uses neither the area argument nor a join. The [two comparisons](HQLaw.lean#L32) hold together for all displacements on each graph carrying the earlier one-copy comparisons.

## A square that hides the change

At $p=1+i$ with norm $2$, take $h^2=3$, $d=ih$, $z=-3$. The [example](HQExample.lean#L38) gives a zero at $p$ and a live trace $-4$ at $q=p^2$. On a realization of the square the [position test](HQBlind.lean#L30) accepts **every** supplied scalar. All the trials exist. The full test accepts precisely the row of $-4$.

The [coordinate control](test_source.py) makes the sign visible. Here $q=2i$. The midpoint readings are $(0,-2)$ and the final readings satisfy $qy=0$ and $qj=4+2c$.

| Change $c$ | Final position | Outgoing $j$ | Required $-q^*$ | Pass |
| ---: | ---: | ---: | ---: | --- |
| 0 | 0 | $-2i$ | $2i$ | No |
| −4 | 0 | $2i$ | $2i$ | Yes |

Omitting the adjoint in this example would accept zero. The [closed witness](HQReturn.lean#L70) recovers the original datum and proves the example through the public theorem. The numerical calculations supply no proof terms.

## What remains

[At an endpoint](HQEndpoint.lean#L39) take all orders, keeping the empty traversal at the original unit. Its two readings pass through unchanged and the [selected sum](HQEmpty.lean#L20) is $1+1$. This gives exactly the set of `ProbeTrace` values. Individual orders can [disagree](../hp-join/README.md#why-the-endpoint-comparison-ranges-over-orders). Their union already has an [extra zero](../zeta-axis/IDENTIFICATION.md#L72).

The next question is what the *closed* family can recover about the open readings. A change $c$ with blank outer positions should give $\tau x=vc$ at the midpoint $x$. Which changes can be realized by a state determined by the midpoint observation? Which of these readings are preserved when orders are extended or compared? These questions precede a common Hilbert space, a densely defined self-adjoint operator there, discreteness and an arithmetic identification with the full nontrivial zeta zero multiset.

## Next comparison

Keep the actual two trials giving the accepted change at squared shift $z$. Write $\Phi_z$ for their two tables of input positions. The midpoint is $v(z)$ and both outer positions vanish. Test them against the two tables for $w$, then reverse the tests. [The earlier mixed pairing](../hilbert-polya/HPCompare.lean#L27) suggests retaining the boundary terms in that argument. The proposed identity is

$$
\tau(z)v(w)^*-v(z)\tau(w)^*
=(z-w^*)\langle\Phi_z,\Phi_w\rangle .
$$

Each copy should contribute one part of the sum. At the join the difference of the outgoing and incoming readings is the very change measured here. This explains where the two trace factors could enter.

In ordinary polynomial coordinates the corresponding equal-shift calculation for real $z$ would give

$$
\tau'(z)v(z)-\tau(z)v'(z)=\langle\Phi_z,\Phi_z\rangle .
$$

At a zero this would tie the slope directly to the size of a state, beyond the [single-scale result](../hp-midpoint/HMSimple.lean#L59). A way to test the slope without assuming differentiation is to change one squared shift at a time. The position after one traversal beginning at each possible cut contributes to the total change.

The [coordinate tests](test_source.py) check the first formula on 975 pairs of shifts and orders, including complex shifts. The second formula, positivity and the sum of the positions over cyclic rotations pass for 2,280 cases, including 12 zeros. The [measured variation](../hp-variation/README.md) proves the two-shift identity and derives a first-order return test at a zero. The [arithmetic comparison](../hp-coefficient/README.md) identifies this change with the linear coefficient of the trace on the same order. The identification of analytic multiplicities remains open.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-source/replay.txt) compiled 222 sources. All 33 local declarations reported no axioms. The general proof checked 3,098 theorems in 3,796 declarations without native natural numbers or the field model. With the closed example the kernel replayed 7,048 declarations and checked 5,539 entire theorem statements. It matched all three input domains to `polar_select` and rejected the corrupted proof. Peak child RSS was 1,008.3 MiB.

The [inventory](../verification/hp-source/summary.json) records the inherited 82 host declarations, 14 project primitives and 13 additional generated recursors. [All 39 tests](test_source.py) passed. The [premise audit](PREMISES.md) identifies the source of the extra column lemma and separates the dependencies of the two experiments.

Run in the RH copy using the [prepared compiler and proof archive](../polarization/README.md#verification). The [checker](check_source.py) waits for the shared single-worker guard with 9,536 MiB limits on both allocation and resident memory. A lost exit reading after an object write permits at most three fresh source retries when an independent peak is below the limit. Each stopped output is discarded. The kernel audit has a single attempt per run.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-source/check_source.py --build HQReturn.lean
python3 -B hp-source/check_source.py --replay
python3 -B hp-source/check_source.py --inventory
python3 -B hp-source/test_source.py
```
