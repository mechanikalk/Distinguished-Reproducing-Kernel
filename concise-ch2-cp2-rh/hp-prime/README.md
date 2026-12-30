# Which prime walks see the signed state?

[Hilbert–Pólya goal](../hilbert-polya/README.md#the-hilbert–pólya-goal) · [Premise audit](PREMISES.md) · [Public theorem](HJReturn.lean#L21)

The [observable action](../hp-observable/README.md) on the repeated edge already has two signed values. The original [trace](../prime-selection/RHProbeWalk.lean#L35) asks for a walk with two complete columns. Does either value give an actual walk with zero trace? If the same prime is traversed again, which readings survive?

For every recovered turn $i$ and Gaussian prime $p$, write $n=pp^*$ and $q=1+n$. Fix a displacement $d$ and put $z=d^2$. Write $\tau_k$ for a trace at the endpoint $p^k$. These formulas abbreviate relations between rows in the same recovered plane.

## Start with the walks

The [last step](HJWalk.lean#L27) has a Gaussian predecessor and a prime factor. At a unit endpoint such a factor is impossible. At a prime endpoint the predecessor must therefore be the literal initial walk. The two [original probe readings](../prime-selection/RHPrimeProbe.lean#L45) applied to each column force the outputs

$$
 (z+n,z),\qquad (1,1).
$$

[Conversely](HJTrace.lean#L41), every set of representatives of those four rows is realized by a walk. This gives the [full trace relation](HJTrace.lean#L63) at $p$, including the nonzero readings.

$$
 \tau_0=2,\qquad \tau_1=1+n+z.
$$

What prevents a different factorization of $p^k$ from changing the answer? [Each last factor](HJFactors.lean#L54) is an associate of $p$, with the same norm. Its cofactor is an associate of the preceding power. [Induction on the recovered count](HJUnique.lean#L32) then gives agreement of all four output rows, even across different frames. [Every positive power](HJUnique.lean#L73) has a walk at each name of its row. At exponent zero the seed specifies the actual name $1$.

Take two successive steps. [Eliminate the intermediate entries](HJEliminate.lean#L45) in the two columns and add the diagonal readings. With actual traces at $p$, $p^k$ and $p^{k+1}$, the [necessary and sufficient test](HJRecurrence.lean#L37) for the next trace is

$$
 \tau_{k+2}+n\tau_k=\tau_1\tau_{k+1}.
$$

In particular, **at a zero of the first trace** the recurrence reduces to $\tau_{k+2}=-n\tau_k$. [Both families of witnesses](HJCycle.lean#L35) exist. [The converse](HJParity.lean#L50) rules out every other zero at that displacement.

$$
 \tau_{2k}=2(-n)^k\ne0,\qquad \tau_{2k+1}=0.
$$

## Compare the same two faces

The old [operator calculation](../hp-observable/HOEigen.lean#L90) tests an actual live state and gives $h^2=q$. Now take $d=ih$. The [comparison](HJCompare.lean#L22) gives $h^2+\tau_1=q$. Thus the first trace vanishes exactly when $h$ is an eigenvalue of the observable action for **that same** $p$. [Both signs](../hp-observable/HOExact.lean#L40) occur. Each [witness](HJWitness.lean#L20) includes the state, the prime walk, a second walk whose diagonal is $(-n,-n)$, and the exclusion of a zero from any walk to that square.

The [centering proof](HJCenter.lean#L32) constructs a real $\lambda$ with $2\lambda=h$, unique by row, and a point $s$ satisfying

$$
 s=\tfrac12+i\lambda,\qquad s+s^*=1,\qquad s-s^*=ih .
$$

The [closed example](HJReturn.lean#L100) uses $p=1+i$, $n=2$ and $h^2=3$. The first six readings starting at the unit are $2,0,-4,0,8,0$ at either sign.

## Consequence for multiplicity

A single signed value returns at every odd power. The endpoint label alone cannot certify a new independent state. Conversely, the square misses both one-step values. This calculation fixes the displacement first. It leaves room for other displacements at longer walks.

There is a separate test for whether the midpoint can carry a nonblank value. The earlier [incidence equivalence](../incidence-line/RHIncidenceReturn.lean#L48) tests a stationary trial on two copies of a string with blank outer endpoints. [Combining it with parity](HJSight.lean#L21) gives a visible midpoint at $p^a$ exactly when $a$ is odd, at either signed value of $p$. For even $a$ the exclusion concerns visibility at that midpoint. It permits a stationary trial which is blank there, as in the [two-edge example](../incidence-line/README.md#why-the-midpoint-matters).

The [shared vertex comparison](../hp-join/README.md) now gives a total action and an exact visible eigenvalue test for each doubled order. At the norm-two prime the [closed example](../hp-join/HKExample.lean#L70) realizes both signs together at the prime and again at the cube. How states in those two realizations are related remains open. The global domain, completion, self-adjointness on that domain, discreteness and comparison with the Riemann zeros including orders of vanishing remain open. The centered points here are attached to finite prime walks.

## Verification

**2026-12-19** · The [guarded replay](../verification/hp-prime/replay.txt) checked 146 sources. All 42 new declarations reported no axioms. The independent general proof checked 2,966 theorems in 3,587 declarations without native natural numbers or the field model. The full replay checked 5,407 theorems in 6,839 declarations. It verified the three binder domains against `polar_select` and rejected a corrupted public proof. Three predecessor modules were discarded and rebuilt after a lost memory reading at exit. Peak child RSS was 996 MiB.

The [inventory](../verification/hp-prime/summary.json) and all 40 [tests](test_prime.py) passed. Run in the RH copy with its [prepared compiler and proof archive](../polarization/README.md#verification). The build and replay use the shared single-worker guard with a 9,536 MiB allocation and RSS limit.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-prime/check_prime.py --build HJReturn.lean
python3 -B hp-prime/check_prime.py --replay
python3 -B hp-prime/check_prime.py --inventory
python3 -B hp-prime/test_prime.py
```
