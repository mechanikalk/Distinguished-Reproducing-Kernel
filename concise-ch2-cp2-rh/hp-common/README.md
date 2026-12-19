# Can two orders keep the same midpoint?

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Public theorem](HAReturn.lean#L32)

A signed value at a prime returns at every odd power. The [measured component](../hp-repetition/README.md) at that value has squared norm $1/(2a)$ when the prime occurs $a$ times. Can we regard these appearances as the same observation inside a larger action?

**At one shared signed value, the two mixed readings can reverse while keeping both midpoint readings exactly when the two repetition counts agree.** At $1+i$ and its seventh power, each observer trial exists separately. One mixed reading must be $1/14$ and the other $1/2$. They cannot be adjoints of one another.

This result is a test for a proposed common domain. It applies when each mixed reading on a local family can be made by a local observer with the prescribed step law. A construction that identifies the two midpoints and preserves these tests fails already at the first and seventh powers. Agreement at a single signed value is only one condition on a global operator.

## What one observer must report

Use the original action $A$ on one doubled graph, its unit midpoint $N$, and an actual signed value $h$ on the [family determined by that midpoint](../hp-midpoint/HMOrbit.lean#L54). Let $W$ be the projection of $N$ at $h$. An observer $B$ is any observed column whose readings obey

$$
\langle B,AY\rangle=h\langle B,Y\rangle
$$

along the successive outputs $Y$ starting at $N$. This [step condition](HASignal.lean#L24) imposes no eigenstate requirement on $B$. In particular, it only checks an orbit within the original space.

- [Existence](HASignal.lean#L45) holds for every aligned initial reading $x$. Scale the two weights of one old eigenstate using its live midpoint reading. No scalar extension is needed.
- [Necessity](HASignal.lean#L65) follows by following the readings of that eigenstate and $B$ through the same successive steps. Their initial proportionality holds on the whole orbit and therefore on every column it determines.
- [Testing the projected component](HARead.lean#L44) gives the exact comparison below. The same observer makes both readings. If the value is removed, [every column in the residual family](HARead.lean#L58) gives zero against $B$.

$$
\exists B\ \text{obeying the step condition},\quad
\langle B,N\rangle=x,\quad \langle B,W\rangle=y
\quad\Longleftrightarrow\quad
x\ \text{is aligned and}\ x\sim y .
$$

Here $\sim$ denotes equality of measured rows. The observer can differ outside the midpoint family. There is no uniqueness claim for the whole table.

## Testing the same component in both orders

Write $W_a,W_b$ for the projected columns on the two orders and $r,s$ for their readings against their own midpoints. They are also the two diagonal masses. The [comparison](HACommon.lean#L33) asks for the following two observer trials at the same $h$.

| Observer on | Initial reading to keep | What it measures next | Forced reading |
|---|---|---|---|
| Order $a$ | $s$ from $W_b$ | The component $W_a$ | $s$ |
| Order $b$ | $r$ from $W_a$ | The component $W_b$ | $r$ |

If the midpoints are identified and both trials read a single mixed pairing in opposite orders, their outputs have to be adjoints. [Allow arbitrary initial readings first](HACommon.lean#L39). Reversal is possible exactly when those initial readings already reverse. This step uses the two observer comparisons alone.

[Now impose the original midpoint readings](HASite.lean#L69). For any choice of representatives and any permitted realization of each order, the old weight theorem gives

$$
r^*=r,\qquad s^*=s,\qquad (2a)r=(2b)s=1.
$$

Reversal requires $s\sim r$. Cancel the live multiplier and then use uniqueness of the half to obtain $a\sim b$. Conversely, equal counts force equal weights. [The construction](HACommon.lean#L69) then supplies both observers passing the mixed test. No assumption of a common vector space enters that implication.

The [odd-power construction](HAPowers.lean#L44) supplies a realization at each count $2k+1$ from one prime observation. The [example](HAExample.lean#L44) gives two controls. Each order passes its own comparison. Changing the first initial reading from $1/14$ to $1/2$ also allows the mixed test to pass. This change loses the original seventh-power reading.

## Exact checks outside Lean

The [coordinate tests](test_coordinates.py) compare both signs of $\sqrt3$ for every ordered pair of counts in $\{1,3,5,7\}$. All 32 comparisons use rational coefficient pairs. They also test two alternatives at the seventh power.

- A change of $3/4$ at the first free position preserves the initial reading $1/2$ and changes the projected result to $1/14$. It appears to restore reversal. The first twelve orbit readings, numbered zero through eleven, still agree with the true observer. The next one differs by $48$. Testing a short initial stretch would accept the wrong observer.
- A change at positions six and eight leaves all orbit readings fixed. The original orbit has rank fourteen and adding the change raises the rank to fifteen. This observer still gives the forced projection reading and is silent on the remaining family, even though it fails the step law on a test outside the midpoint family.

## Where the obstruction ends

The mixed test uses locally represented observers and an identified unit. A proposed larger action has to justify these comparisons or explain how the local observations change on passage to that action. The next test is whether the two original unit readings force a particular change of scale between modes and whether those changes compose over successive orders. Even consistent changes of scale would leave the construction of a common dense domain, analytic self-adjointness, discreteness and the arithmetic identification of all spectral multiplicities.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-common/replay.txt) compiled 321 sources. All 22 local declarations reported no axioms. The general proof checked 4,089 declarations including 3,331 theorems without native naturals or the field model. The full replay checked 7,341 declarations in an empty kernel and recorded 5,772 theorem statements. It verified all three input domains and rejected a corrupted public proof. Seven incomplete memory readings led to discarded objects and successful guarded retries. Peak recorded child RSS was 1,026.4 MiB under the 9,536 MiB limit.

The [saved inventory](../verification/hp-common/summary.json), 36 package tests and three coordinate tests passed. The [premise audit](PREMISES.md#dependency-audit) identifies the inherited suppliers.

Run from this copy with the [prepared compiler and archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-common/check_common.py --build HAReturn.lean
python3 -B hp-common/check_common.py --replay
python3 -B hp-common/check_common.py --inventory
python3 -B hp-common/test_common.py
python3 -B hp-common/test_coordinates.py
```
