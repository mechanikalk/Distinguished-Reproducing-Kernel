# The observable action on one repeated edge

[Research list](../RESEARCH-TOPICS.md) · [Hilbert–Pólya goal](../hilbert-polya/README.md) · [Premise audit](PREMISES.md)

The [previous paired relation](../hp-transport/README.md) admits an extra zero state and two distinguishable outputs for one input on the repeated edge. Which directions do the original comparisons actually detect?

[The public theorem](HOReturn.lean#L27) gives an answer for every recovered scalar $p$. In the coordinates selected by the comparisons, the action is

$$
 T(x,y)=(q y,x),\qquad q=1+pp^*.
$$

It is defined everywhere on these observed coordinates, is single-valued up to equality of rows and passes exactly its own adjoint test. Each of its two opposite eigenvalues satisfies $h^2=q$. The shifted action has a unique preimage for every target precisely away from these two values. The same test is obtained independently by summing the two diagonal readings of the old one-step prime probe at $d=ih$.

These are finite statements in the recovered geometry. The theorem covers a single multiplier repeated with blank outer values. It gives no global spectrum or zeta identification.

## From the original readings to the space

Use [the previous graph](../hp-transport/HTEdge.lean#L27) on [two tested places](HOPlaces.lean#L23). For a trial $(0,x,0)$ the input table and the table of discrepancies are

$$
 X(x)=(0,x),\qquad D(x)=(x,-p^*x).
$$

Here $x$ can be any point of the recovered plane. The equation for the second entry of $D$ comes from [reproducing the whole column](../incidence-line/RHIncidenceColumns.lean#L32). The old finite sum and its pairing are retained. Write $[x,y]$ for the recovered point pairing, linear in the first argument. All equalities of readings are equalities of rows. Multipliers beside tables [decode to the same two coordinates](HOPlaces.lean#L69) regardless of the names used.

Apply [one test](HOVisible.lean#L26) separately to each family. A table survives if it pairs to zero with **every** direction pairing to zero with the entire original family. This asks what is seen under two applications of orthogonality. No eigenvalue, displacement, trace or proposed coordinate equation occurs in the test.

| Family | Directions missed by the entire family | What testing them forces |
| --- | --- | --- |
| Inputs | $(t,0)$ for every point $t$ | For a candidate $(a,b)$ take $t=a$. The squared length of $a$ vanishes, so $a=0$. |
| Responses | $(pt,t)$ for every point $t$ | The pairing with $(a,b)$ is $[t,p^*a+b]$. Take $t=p^*a+b$. Its squared length vanishes, so $b=-p^*a$. |

The [first test](HOSpace.lean#L36) and [second test](HOSpace.lean#L59) prove both directions. Every surviving table agrees on its two coordinates with an actual member of the appropriate family. Conversely, every such member survives, as does every scalar multiple. Thus the two applications of orthogonality give precisely $X(x)$ and $D(y)$ here, with $x$ and $y$ initially independent. [Each coordinate pair occurs](HOColumns.lean#L67).

## Can the previous transport recover the space on its own?

Yes, on this edge. Keep the [earlier forward comparison](../hp-transport/HTAction.lean#L37) $F(A,E)$, with no new restriction on either end. The [two descriptions agree](HOForth.lean#L54).

$$
 (A,B)\text{ passes the two tests}
 \quad\Longleftrightarrow\quad
 (\exists E,\ F(A,E))\ \land\ (\exists C,\ F(C,B)).
$$

The right side uses only the original transport. The input and response can come from different pairs. Requiring one pair to supply both would wrongly tie the independent joins $x$ and $y$ together.

[One direction holds for any relation](HOForth.lean#L28) admitting the original finite sum. A direction missed by all inputs gives a valid reverse comparison with a blank response. Testing a forward pair against it forces the input reading to vanish in that direction. Exchanging which column is blank gives the response test. For the converse on this edge, realize the join for each surviving slot and [return through the original columns](HOConstruct.lean#L28). This supplies both forward witnesses before considering any eigenvalue.

This proves equivalence of two tests on the repeated edge. For longer strings [every seen input has a forward partner](../hp-join/HKInput.lean#L48). The [reverse construction](../hp-join/HKReverse.lean#L107) supplies a reverse partner for each seen response. Whether every such response also lies in the forward range remains open.

## Why the action is determined

Take $U=(X(x),D(y))$ and $W=(X(u),D(v))$. The original sum of the slots now reads

$$
 \langle U,W\rangle=[x,u]+q[y,v].
$$

The [response weight](HOMetric.lean#L50) is the sum of the two original discrepancies' contributions. The [positivity proof](HOMetric.lean#L35) uses the recovered cone to rule out cancellation of the unit by $pp^*$. The choice of unit weight on each original table is consistent with the [earlier balance theorem](../hp-transport/HTBalance.lean#L35). The factor $q$ only appears after evaluating those tables.

Keep the [old action on both slots](../hp-transport/HTAction.lean#L44) and require that both ends pass the new test. The original forward pair carries $X(x)$ to $D(x)$. Testing $D(y)$ against every $D(u)$ gives $q[y,u]=[q y,u]$, supplying the reverse pair. Together they [construct an output](HOConstruct.lean#L64) with coordinates $(q y,x)$ for every $(x,y)$.

The [adjoint comparison](HOAdjoint.lean#L85) quantifies over this smaller space on both sides. Every test input has an output. Any other proposed adjoint output agrees with the constructed one against all such inputs. Tests $(u,0)$ and $(0,u)$ separate the two coordinates by the recovered frame and cancellation of the live factor $q$. This proves equality with the full algebraic adjoint on the observable space, including its domain. [Applying the action twice](HOAdjoint.lean#L98) gives $(qx,qy)$.

## Two independent spectral tests

**Eigenstates.** Test the eigen-equation against every observable table. [Both coordinate equations follow](HOScale.lean#L64). For a live state the [exact condition](HOEigen.lean#L60) is

$$
 y\ne0,\qquad x=hy,\qquad h^2=q.
$$

Every live $y$ is available. The state for a fixed sign is therefore parametrized by a point of the plane. A fixed sign does not select one vector. The [root argument](HOExact.lean#L40) obtains a real square root from positivity in the recovered cone, obtains its additive inverse, separates them and excludes every other root. [Every observed eigenstate](HOExact.lean#L24) passes even the old test against all tables.

**Shifted action.** [HOShift](HOShift.lean#L25) tests the actual output of $T$ against a shifted input and any target $(u,v)$. [Eliminating the first coordinate](HOShift.lean#L33) gives exactly

$$
 (q-h^2)y=u+hv,\qquad x=hy+v.
$$

Away from the two roots [every target has one preimage by rows](HOShift.lean#L64). At a root the target $(1,0)$ is impossible. This is an algebraic inverse calculation. No topology or assertion about bounded inverses on a completion enters it.

## The independent diagonal comparison

Choose any recovered quarter-turn $i$ and any unit frame. For any recovered scalar $h$, put $d=ih$. The [one-step diagonal test](HOCompare.lean#L25) uses two evaluations of the earlier [prime probe](../prime-selection/RHPrimeProbe.lean#L45). The evaluations give $d^2+pp^*$ and $1$. Their sum vanishes precisely when $d^2+q=0$. This calculation uses neither the graph nor the operator.

The [return to the graph](HOExact.lean#L72) uses an actual original member in both directions. The [comparison theorem](HOCompare.lean#L53) then identifies all three conditions on the same data.

$$
 \text{zero diagonal sum at }d
 \quad\Longleftrightarrow\quad
 \text{original graph null at }d
 \quad\Longleftrightarrow\quad
 h\text{ is an observed eigenvalue}.
$$

The operator is constructed before making this comparison. With the proposed normalization $s=1/2+i\gamma$ and $d=2s-1$, this would give $h=2\gamma$. The comparison uses every recovered multiplier $p$. It assumes no primality and gives no identification of $s$ with a zeta zero.

For example, take $p=1+i$ in the [earlier coordinate example](../incidence-line/README.md#why-the-midpoint-matters). Then $pp^*=2$. The response contributes $1+2=3$, so $T(x,y)=(3y,x)$ and $T^2(x,y)=(3x,3y)$. This gives $d=\pm i\sqrt{3}$ and $d^2=-3$. In the [exceptional cubic pair](../joint-reflection/EXCEPTION.md) it is the **square** $d^2$ that equals $\pm i\sqrt{3}$. The two conditions are distinct. This example illustrates the formula and supplies no premise.

## Which zero survives?

[The same repeated edge](HOBoundary.lean#L34) excludes a graph zero, allows a zero state on the full ambient tables and excludes zero under the observed action. The reason is that the old second-slot state $(p,1)$ pairs to zero with every original response. It fails the new test against itself. On any finite graph [all original lifts survive](HOVisible.lean#L67), and [a separate witness](HOExample.lean#L24) retains a genuine zero. The rule never singles out the number zero for removal.

## Next implication

The [joined action](../hp-join/README.md) keeps the common vertex free until the outer endpoints close. Its seen inputs are exactly those with blank weighted first entry. Matching the two boundary coefficients supplies the reverse partner. The midpoint can still miss a stationary trial, as the [incidence argument](../incidence-line/README.md#why-the-midpoint-matters) anticipates. The [repeated midpoint comparison](../hp-midpoint/README.md) retains both eigenvalues on the repeated edge. The [finite converse](../hp-return/README.md) keeps exactly the visible eigenpairs on every order carrying the simultaneous trial comparisons.

The [prime-walk comparison](../hp-prime/README.md) extends the [one-step diagonal](HOCompare.lean#L25) to the original [trace](../prime-selection/RHProbeWalk.lean#L35). At a prime endpoint either signed value yields a walk with zero trace at $d=ih$. At that same displacement the trace vanishes exactly at the odd powers. The [arithmetic recurrence](../hp-prime/HJRecurrence.lean#L37) is derived independently of the action.

Multiplicities across strings and the selection of a common space under refinement still require proofs. The global objective also needs a Hilbert space, a densely defined self-adjoint operator, discreteness, and independent identification with precisely the nontrivial Riemann zeros and their orders of vanishing.

## Verification

**2026-12-19** · The fresh guarded replay rebuilt 130 source files. All 78 new declarations reported no axioms. The independent kernel checked 3,422 declarations and 2,835 theorems without native natural numbers or the field model. The replay including the closed witness checked 6,676 declarations and 5,278 theorem statements. It matched all three input binders against `polar_select` and rejected a corrupted proof of `ho_return`. The peak child RSS was 895.5 MiB. The saved inventory and all 36 package tests passed.

The [dependency comparison](PREMISES.md#inherited-rules) checks the exact difference from the previous theorem. The observed space, action, adjoint equality, square law and shifted inverse draw on no additional older declarations. Five existing declarations enter the spectral and diagonal comparisons. The general proof still inherits the same 82 host declarations, 14 project primitives and 13 other generated recursors.

The [checker](check_observable.py) uses the single guarded Lean worker, with allocation and resident-memory limits of 9,536 MiB. Run from the RH copy with the [prepared compiler and proof archive](../polarization/README.md#verification).

The guard stops a worker if its resident memory cannot be read or the limit is reached. If a stop follows an object write and the operating system independently reports a child peak below the limit, the checker discards that output and makes one fresh guarded attempt for the module. An unavailable peak, a peak at or above the limit, a second stop, or any stop during the kernel audit fails the run.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-observable/check_observable.py --build HOReturn.lean
python3 -B hp-observable/check_observable.py --replay
python3 -B hp-observable/check_observable.py --inventory
python3 -B hp-observable/test_observable.py
```

See the [dependency summary](../verification/hp-observable/summary.json), [kernel ledger](../verification/hp-observable/kernel.json.gz), [replay log](../verification/hp-observable/replay.txt) and [controls](test_observable.py). The Python examples and deliberately damaged inventories supply no Lean proof data.
