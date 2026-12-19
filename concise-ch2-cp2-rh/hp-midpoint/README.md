# What does repeated observation at the midpoint determine?

[Hilbert–Pólya plan](../hilbert-polya/README.md#the-hilbert–pólya-goal) · [Premise audit](PREMISES.md) · [Research list](../RESEARCH-TOPICS.md)

The [joined action](../hp-join/README.md) revealed a difficulty. An input can be stationary while its midpoint reads zero. Yet the original trace sees precisely the modes with scalar weighted input and a live midpoint. Can we use that same reading to find a family on which both requirements follow?

[The public theorem](HMReturn.lean#L35) constructs a unit test $N$ at the common vertex of two copies of every nonempty finite order of Gaussian covers. It follows that test through the paired action $T$. Keep exactly those tests whose readings are determined by these successive observations. On this family the action is total, has a unique output by weighted rows, and equals its algebraic adjoint. **Every eigenstate is visible. At a fixed eigenvalue its first reading determines the entire state by rows.** Each eigenvalue gives an original trace zero. At a prime the comparison runs both ways and gives the entire trace value.

## What counts as determined?

Write $\langle U,Y\rangle$ for the recovered pairing of the two weighted tables. All equalities of readings below mean agreement of comparison rows. The [orbit](HMOrbit.lean#L33) contains $N$ and every successive output, including all presentations allowed by the action. Its definition uses closure under a step.

Call $Z$ determined when any two observed states $U,V$ agreeing on the orbit also agree at $Z$.

$$
\bigl(\forall Y\ \text{in the orbit},\ \langle U,Y\rangle=\langle V,Y\rangle\bigr)
\quad\Longrightarrow\quad
\langle U,Z\rangle=\langle V,Z\rangle .
$$

[This criterion is equivalent](HMAgree.lean#L54) to the [formal definition](HMOrbit.lean#L54) allowing a common factor in the comparison. The proof absorbs the factor into the two weights of an observed state. The test can be asked for **any** initial state on a total observed action. It mentions no eigenvalue, alignment of entries, trace or zero.

The [exchange law](HMOrbit.lean#L64) moves a step from the test to both observers. If they agree on the successive readings, their outputs agree on the same readings. Thus [every output of a determined test is determined](HMOrbit.lean#L80). A second check is [closure under a supplied combination of readings](HMAdd.lean#L42). This requires an actual observed state producing the proposed combination.

## Why one reading suffices at one eigenvalue

[Restrict both sides](HMRestrict.lean#L21) of the action to the determined family. The adjoint test quantifies over every retained input and output pair. To compare an adjoint candidate with a supplied output, continue the action once from each. These two tests force the [paired square of their difference](../hp-join/HKRead.lean#L121) to vanish. [Equality with the adjoint](HMRestrict.lean#L46) follows at every input. The argument only needs the existence of these continuations.

The [eigenpair test](HMRestrict.lean#L69) also uses only retained tests. The input and output alone [recover the full eigenpair comparison](HMRestrict.lean#L77). This gives reality and the equation

$$
\langle U,TY\rangle=h\langle U,Y\rangle
$$

for every observed step from $Y$. Consequently two eigenstates at the same $h$ that have proportional readings at $N$ [keep that proportion](HMSignal.lean#L48) along the entire orbit.

1. Suppose $\langle U,N\rangle=0$. Its entire sequence is zero. Because $U$ is determined, [its self-pairing would vanish](HMSignal.lean#L69), contrary to the live state condition.
2. For another eigenstate $V$ at $h$, divide its first reading by the now proved nonzero reading of $U$. Both $U$ and $V$ are determined, so the same ratio holds when testing at each of them. [The paired square forces](HMSimple.lean#L59) the same single nonzero factor at every measured position of both slots. Cancellation proves uniqueness of the factor by rows.

This is a finite simplicity result. It includes the case $h=0$ if a live eigenstate exists there. A statement about orders of vanishing of zeta would additionally require a multiplicity-preserving identification.

## Why the scalar condition follows

The [probe](HMProbe.lean#L26) reads the pairing of the weighted midpoint input with the recovered unit $e$. Its self-pairing is $e$. [Construction](HMProbe.lean#L140) puts a unit at the first place of the second copy and keeps the outer ends blank. For fixed labels the probe is [unique by weighted rows](HMAgree.lean#L83). The same construction supplies two additional facts.

- A [single-position test](HMNeedle.lean#L33) perpendicular to the unit can measure each transverse entry. Away from the first position this test can have blank first entry, so the earlier input criterion admits it.
- The [edge discrepancy](HMKeep.lean#L23) preserves both the scalar axis and its perpendicular direction when the corresponding inputs and endpoint lie there. This survives composition through a free common vertex.

Starting from scalar slots, the forward discrepancy remains scalar. Test the reverse comparison against the transverse inputs. They give zero, so [separation at every position](HMAxis.lean#L59) forces the reverse slot to be scalar too. Thus [both slots stay scalar](HMAxis.lean#L83) along the orbit. A transverse observer with blank second slot misses this entire orbit. It must miss every determined test. The same separation then forces the [weighted first slot of every determined test](HMVisible.lean#L36) onto the scalar axis.

Combining this with the nonzero reading [gives both clauses of visibility](HMVisible.lean#L65). For $d=ih$, [each set of columns representing the order](HMVisible.lean#L76) has zero diagonal sum. Such columns exist and the original endpoint trace admits zero. This implication works at every order. Different orders at one endpoint can [give different answers](../hp-join/README.md#why-the-endpoint-comparison-ranges-over-orders).

## Exact comparison at a prime

On the old repeated edge the [unit test and its first output](HMEdge.lean#L38) have coordinates $N=(1,0)$ and $TN=(0,1)$. The self-pairing of $TN$ gives $q=1+pp^*$. Every $h$ with $h^2=q$ supplies the state $(h,1)$. Its [readings](HMEdge.lean#L80) are a combination of the first two tests. This proves membership in the determined family. Conversely the old square law applies to every retained eigenpair. The [result on this edge](HMPrime.lean#L37) precedes any prime trace comparison.

For a Gaussian prime $p$, the [independently derived arithmetic test](../hp-prime/HJReturn.lean#L21) now gives the [identity](HMPrime.lean#L69)

$$
\mathrm{ProbeTrace}(ih,p,t)\quad\Longleftrightarrow\quad
h^2+t=\langle TN,TN\rangle=1+pp^* .
$$

The trace vanishes exactly at the two opposite eigenvalues. Both states occur on one action and are orthogonal. The [closed witness](HMReturn.lean#L99) realizes $p=1+i$ and $h^2=3$. The existence proof recovers the original input and applies the public theorem.

## Next implication

At a general order, does a zero diagonal sum force a corresponding eigenstate in the determined family? The earlier proof supplies a visible eigenstate. The missing step is agreement at that state for **arbitrary observers** agreeing on the orbit. Uniqueness among eigenstates alone would leave this step open.

The [coordinate controls](test_midpoint.py) suggest an exact test. Let $\tau(z)$ be the diagonal sum and let $S$ act on the first slot by taking a discrepancy and then its reverse. For 340 orders of lengths one through four, $\tau(-S)$ kills the midpoint input $x$. Each of $x,Sx,\ldots,S^{m-1}x$ reaches a new position toward the left boundary for an order of length $m$. In the tested examples write $\tau(-X)=(X-a)B(X)+\tau(-a)$. The supplied candidate $y=B(S)x$ then satisfies

$$
(S-a)y=-\tau(-a)x .
$$

In the tested zero cases it remains live at the midpoint. The tests include two permutations with the same endpoint and different residuals at $a=7$, and a stationary state missed by the midpoint at $a=3$. These calculations are exploratory. An order with a zero trace and **no** retained eigenstate would refute the proposed converse.

There is a more direct question using only the two copies and the old [column comparison](../incidence-line/RHWeakColumns.lean#L119). The following is a proposed proof route.

1. Follow two observers agreeing on the orbit. Write $E$ for moving both observers forward twice. Their scalar input readings agree at the midpoint and both outer ends. On each copy take the difference of the two scalar readings at each position, multiplied by the product of the preceding cover factors.
2. Starting from position $u=0$ and an initial reading $b$, try to recover the [two updates](../RHPrimeOrder.lean#L20) along that copy with $b'=b-Eu$ and $u'=nu+b'$. Here $n$ is the norm at the current step. Prove that the initial readings returning to position zero are closed under shifting, weighting and adding. This would put every intermediate position reading in that same family. A [finite check](test_midpoint.py) tests the two copies separately on 117 orders.
3. For the state supplied by [the old lift](../hp-transport/HTLift.lean#L75), use the reverse comparison to read its response through a single step on the observers. Thus both slots could be tested using scalar input readings. This avoids division by $h$. Show that the difference $c$ in the full eigenstate reading is an allowed initial reading. By exchange $Ec=h^2c$.
4. For this $c$, the two updates would be exactly the second column at $z=-h^2$ times $c$. The final position would give $vc=0$ with $v$ the upper-right entry. [A zero trace forces that entry live](../incidence-line/RHWeakColumns.lean#L119), giving the required agreement.

The missing proof must track the actual two copies through the joins. The old matching certificate alone retains ranges of trial readings and the midpoint. It gives no such recurrence on pairs of observers.

Even a two-way finite comparison would leave the passage to a common Hilbert space, the dense domain and self-adjointness there, discreteness, and an independent identification with all nontrivial zeta zeros including multiplicities. The centered ordinate is $h/2$. [Collecting the finite zeros](../zeta-axis/IDENTIFICATION.md#L72) already gives an extra value.

## Verification

**2026-12-19** · [Fresh guarded replay](../verification/hp-midpoint/replay.txt) compiled 182 source files. All 61 local declarations reported no axioms. The independent general replay checked 3,043 theorems in 3,706 declarations without native natural numbers or the field model. Including the closed example it checked 5,484 theorem statements in 6,958 declarations. The kernel matched all three input binders against `polar_select` and rejected a corrupted proof. Peak child RSS was 1,000.6 MiB.

The [inventory](../verification/hp-midpoint/summary.json) retains the original 82 host declarations, 14 project primitives and 13 additional generated recursors in the general derivation. [All 36 tests](test_midpoint.py) cover the guard, inputs, proof dependencies, public conclusions and finite comparisons.

The [premise audit](PREMISES.md) distinguishes the general derivation from the closed example. Use the [prepared compiler and proof archive](../polarization/README.md#verification) from the RH copy. The [checker](check_midpoint.py) waits for the shared single-worker guard and limits allocation and RSS to 9,536 MiB.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-midpoint/check_midpoint.py --build HMReturn.lean
python3 -B hp-midpoint/check_midpoint.py --replay
python3 -B hp-midpoint/check_midpoint.py --inventory
python3 -B hp-midpoint/test_midpoint.py
```
