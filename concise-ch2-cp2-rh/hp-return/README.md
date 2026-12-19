# Which eigenstates does a single observation retain?

[Hilbert–Pólya plan](../hilbert-polya/README.md#the-hilbert–pólya-goal) · [Premise audit](PREMISES.md) · [Research list](../RESEARCH-TOPICS.md)

The [midpoint construction](../hp-midpoint/README.md) placed a unit test $N$ at the join of two copies of a finite order of Gaussian covers. Follow $N$ through the paired action $T$. Keep a test $Z$ when **any two observers** agreeing at every successive output of $N$ also agree at $Z$. The resulting family is called `HMCore`.

The [public theorem](HNReturn.lean#L40) gives a construction for every nonempty order. For each realization carrying the [proved comparisons](HNFamily.lean#L40), the restriction to `HMCore` keeps **exactly the visible eigenpairs of the original action**. The same input, output and value work on both sides. Visibility means that every weighted first entry being tested lies on the scalar axis and the weighted first entry at the midpoint is live.

For $d=ih$ and $z=d^2$, let $\tau(z)$ be the diagonal sum of columns representing that order. For every aligned $h$,

$$
\exists U,V\ \text{forming a retained eigenpair at }h
\quad\Longleftrightarrow\quad \tau(z)=0 .
$$

[The proof](HNExact.lean#L69) supplies the equivalence for **every** representing set of columns. The action and observation stay fixed while $h$ varies. The action is total and agrees with its algebraic adjoint on the retained family. Every eigenvalue is real and nonzero, and the first reading fixes a state at that value up to a single nonzero scale by weighted rows. The corresponding centered ordinate is $h/2$.

## Why an observer cannot miss a visible eigenstate

Agreement between eigenstates at one value would be insufficient. The two observers can be arbitrary states of the observed space. We need to control the difference of all their readings at the proposed eigenstate.

### Follow the two observers

[Agreement on the orbit](HNBlind.lean#L20) persists after advancing both observers once, by moving a step across the pairing. A given state can have many presentations of its output. [Collect all successor pairs](HNFuture.lean#L54) together. The first members agree with one another by weighted rows, as do the second members. Each original pair admits a singleton family. Write $\delta$ for advancing such a family **twice**.

At each measured position take the difference of the two first entries projected on the unit. The [readings](HNObserve.lean#L43) are relations. They allow every representative. Advancing twice measures a forward discrepancy and its reverse. At one cover $p$ let $U,Y$ be the position readings before and after the cover, and $H,J$ the incoming and outgoing boundary readings. The [two comparisons](HNChart.lean#L71) give

$$
pJ+U\circ\delta=H,\qquad p^*U+J=Y .
$$

All equations here mean equality of comparison rows. The [join](HNChart.lean#L91) shares both the position and the boundary reading. [Two actual trials](HNScene.lean#L45) supply all the equations at once.

### Return to a blank position

Call a reading $B$ admissible if it can serve as the incoming boundary reading on one copy with **both positions at its ends blank**. The [outgoing boundary reading](HNRead.lean#L91) is free. [Admissible readings](HNClosure.lean#L67) include blank readings and are closed under sums, scalar weights and advancement.

The equations have a second consequence. If $U,H$ are admissible, [so are $Y,J$](HNAdvance.lean#L78). The factor inverted here is the live cover $p$. Thus every position reading of a run returning to a blank position is admissible.

The observers agree at the midpoint because $N$ itself is among the tests. The outer ends are blank. [Apply the argument to each copy](HNFamily.lean#L57). All measured positions now give admissible readings for **one and the same order**. By [summing against a scalar first slot](HNTotal.lean#L69), so does the difference $B$ of the observers' total first-slot readings against it.

### Compare the same reading with the second column

For a stationary trial the earlier [lift](../hp-transport/HTLift.lean#L75) supplies an eigenstate. Exchange twice against this state. Its first-slot difference satisfies [a second equation](HNMeasured.lean#L45),

$$
B\circ\delta=h^2B=-zB.
$$

Start a run at position zero with incoming reading $B$. Clear the accumulated cover product $q$ at each step. [The edge equations](HNWave.lean#L93) now give precisely the second-column updates

$$
g'=g+zv,\qquad v'=pp^*v+g',\qquad (v_0,g_0)=(0,1).
$$

[The same induction](HNColumns.lean#L40) constructs columns representing the original order and proves that the last position $Y$ and boundary reading $J$ satisfy $qY=vB$ and $qJ=gB$. Since $B$ is admissible, $Y=0$. The independently recovered [area comparison](../incidence-line/RHWeakColumns.lean#L119) gives $v\ne 0$ at a trace zero. Consequently [every such difference vanishes](HNColumns.lean#L95).

Apply this to a [singleton pair](HNMeasured.lean#L78). The observers agree on the first slot. [One further exchange](HNLift.lean#L34) gives agreement on the response as well. This proves membership in the determined family [without division by $h$](HNRecovery.lean#L43).

### Recover the actual pair

The lift used a particular presentation. To return to an arbitrary visible eigenpair, [keep its output rows](HNSame.lean#L61) when passing to the stationary trial. At $z=0$ the two companion entries of the columns stay equal by rows to the unit. Their [positive area](HNOrigin.lean#L39) then gives $\tau(0)=1+\text{area}$, which is live. This rules out $h=0$.

Agreement of the outputs therefore gives agreement of the inputs by [cancelling $h$ in all paired readings](HNSame.lean#L42). [The original pair itself](HNExact.lean#L41) survives. In the other direction the midpoint law already gives visibility.

## Orders, endpoints and multiplicities

The [endpoint statement](HNEndpoint.lean#L61) quantifies over orders. A zero of `ProbeTrace` at $q$ is equivalent to a retained eigenpair on **some** order reaching $q$. Passing from an older graph to this statement preserves the order and may replace the graph. Different orders can disagree at the [same endpoint](../hp-join/README.md#why-the-endpoint-comparison-ranges-over-orders).

The [closed example](HNReturn.lean#L104) uses the prime $1+i$. At $h^2=3$ its square misses both signs and its cube retains both signs as orthogonal eigenstates on the same action. Here are the [coordinate checks](test_return.py) at $z=-3$.

| Number of copies of the prime in the order | Second column position $v$ | Trace $\tau$ | Both signs retained |
| --- | ---: | ---: | --- |
| 1 | 1 | 0 | Yes |
| 2 | 0 | −4 | No |
| 3 | −2 | 0 | Yes |

Finite simplicity by rows does not yet give the order of a zeta zero. The [extra finite value](../zeta-axis/IDENTIFICATION.md#L72) still rules out taking the union of the finite zeros. A common Hilbert space, dense domain, analytic self-adjointness, discreteness and a separate arithmetic identification with the complete multiset remain open.

## Next comparison

Can we measure the **value** of the trace at every displacement, including when $v=0$? The old [double traversal](../incidence-line/RHWeakDouble.lean#L45) only reads the trace times the midpoint position. Try changing the boundary reading by $c$ at the join, leaving its position $x$ intact. If $y$ is the final position, the proposed law is

$$
qy+vc=\tau x .
$$

The [coordinate controls](test_return.py) test this proposal on 2,280 combinations of norms and squared values, with four choices of initial reading and source. Even equal traces can leave different responses. At zero shift the orders with norms $(2,5)$ and $(5,2)$ both give $\tau=11$, while $v$ is $6$ and $3$ respectively. A unit source on a closed run would then give different positions $6/11$ and $3/11$.

When $v=0$ the position alone can lose the trace. The [two boundary tests](../hp-source/README.md) resolve this case. Start at position zero with incoming reading $q$. The unique change that returns the position to zero and the final boundary reading to $-q^*$ equals $\tau$. The [square example](../hp-source/HQExample.lean#L38) proves that the final position alone can admit every scalar. The formula for arbitrary initial boundary readings above remains a separate question.

## Verification

**2026-12-19** · [Guarded replay](../verification/hp-return/replay.txt) rebuilt 209 sources. All 104 new declarations reported no axioms. The general proof checked 3,154 theorems in 3,852 declarations without native natural numbers or the field model. With the closed witness, the kernel replayed 7,104 declarations and recorded 5,595 entire theorem statements. The kernel matched the three input domains with `polar_select` and rejected a corrupted proof. Peak child RSS was 971.0 MiB.

The [inventory](../verification/hp-return/summary.json) retains the 82 host declarations, 14 project primitives and 13 additional recursors inherited by the general proof. [All 37 tests](test_return.py) passed. The [premise audit](PREMISES.md) covers the hypotheses inside the conclusions, including the construction of both copies.

Run from the RH copy with the [prepared compiler and proof archive](../polarization/README.md#verification). The [checker](check_return.py) waits for the shared guard, with one worker and limits of 9,536 MiB for allocation and RSS. If a source compile loses the exit memory reading after writing an object, the object is discarded. The guarded retry must succeed. The kernel audit has a single attempt per run.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-return/check_return.py --build HNReturn.lean
python3 -B hp-return/check_return.py --replay
python3 -B hp-return/check_return.py --inventory
python3 -B hp-return/test_return.py
```
