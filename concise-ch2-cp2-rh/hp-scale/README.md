# What preserves the pairings at a shared signed value?

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Public theorem](HBReturn.lean#L37)

The [previous comparison](../hp-common/README.md) rules out keeping both original midpoint readings across unequal repetition counts when local observers must give mutually adjoint outputs. There is still a natural question about one shared signed value $h$. Can its observers be matched in a way that preserves what they measure against one another?

**For every relation passing the pairing test, one multiplier $c$ governs all aligned matches.** From count $a$ to count $b$ its magnitude is fixed by

$$
b\,cc^*=a.
$$

All multipliers satisfying that equation preserve the pairings. This holds even though the proposed match can begin as an arbitrary relation. We use agreement of observed rows throughout.

## What the original action determines

Keep one of the existing doubled graphs, its midpoint $N$ and a signed eigenvalue $h$ of the family determined by that midpoint. Use the [old observer condition](../hp-common/HASignal.lean#L24) on successive outputs. An [observer on this line](HBLine.lean#L27) belongs to the determined family and has initial reading $x=\langle B,N\rangle$.

- [Every aligned reading occurs](HBAction.lean#L40), including zero. Equal initial readings give [equal weighted slots](HBView.lean#L64) at every active position.
- [The action sends](HBLine.lean#L38) such a reading to $hx$. The same multiplier works against the entire determined family. The live observers are [exactly the eigenstates](HBLive.lean#L27) at $h$.
- Let $W$ be the component of $N$ on this mode. Use its actual reading $r=\langle W,N\rangle>0$. Two observers $B,C$ with initial readings $x,y$ give the [measured identity](HBLine.lean#L62)

$$
r\langle B,C\rangle=xy^* .
$$

To see why, compare $B$ and $W$ with the same old eigenstate $U$. Both are proportional to $U$ when tested at $N$ and $C$. Hence $\langle W,N\rangle\langle B,C\rangle=\langle B,N\rangle\langle W,C\rangle$. The [old component test](../hp-common/HARead.lean#L28) gives $\langle W,C\rangle=\langle N,C\rangle=y^*$. This argument works when either observer is zero. No count or arithmetic trace enters it.

## Why a single multiplier is forced

On the other order write $s$ for the corresponding midpoint weight. A [trial relation](HBTransfer.lean#L28) proposes at least one aligned target for each aligned reading. Each pair of matches must preserve the actual pairing measured on the two graphs. There is no additivity, multiplication, injectivity or surjectivity condition in this test. Extra pairs involving unaligned names lie outside the measured tables.

Choose any aligned image $c$ of the unit reading. For a match $x\mapsto u$, test that pair against $1\mapsto c$. If $m$ is the common pairing, [the two measurements](HBTransfer.lean#L34) give

$$
rm=x,\qquad sm=uc^*.
$$

First set $x=1$ and $u=c$. Then $s=cc^*r$. In particular $c$ is live. Return to any $x$ to obtain $uc^*=cxc^*$. This [forces $u=cx$](HBTransfer.lean#L50). [Conversely](HBTransfer.lean#L72), the magnitude equation makes both readings agree for every pair. Every target [is reached up to rows](HBLive.lean#L53), and [successive readings still match](HBLive.lean#L68).

Only now use the [arithmetic weights](../hp-common/HASite.lean#L69), $(2a)r=(2b)s=1$. The [count comparison](HBMixed.lean#L63) gives $b\,cc^*=a$ in both directions. The scale here acts on a reading against its own midpoint. Applying it directly to the projected columns as coefficients would reverse the ratio.

## What reversal and composition add

Move the first component's reading to the second order as $cr$. Try to move the second component's reading back as $ds$. Once the forward map preserves the pairings, the [previous mixed test](HBMixed.lean#L84) passes exactly when $cd=1$. This fixes the reverse given the forward map. Neither test selects a phase. [Rotating the forward map](HBPhase.lean#L28) by the recovered quarter-turn and the return map by the opposite turn gives a different pair that still passes both tests.

We can also ask for a positive image of the unit. This is an **additional orientation condition**. Taking a norm in the recovered plane [constructs such an image](HBPositive.lean#L43). Two positive candidates [agree by rows](HBPositive.lean#L60). Consequently the [positive transfers compose](HBPositive.lean#L80) through any intermediate table at the same signed value. The direct and two-step transfers agree, and the return trip gives the unit.

At $1+i$ the [closed example](HBExample.lean#L52) follows a signed value with $h^2=3$ through counts 1, 3 and 7. The first-to-seventh multiplier has squared magnitude $1/7$. The unchanged readings fail both the pairing and mixed tests. The positive transfer and its inverse pass, and the third power gives the same transfer as the direct route.

The [exact coordinate checks](test_coordinates.py) exercise both signs of $\sqrt3$, complex initial readings and counts 1, 3, 5 and 7. All 32 ordered comparisons and 128 paths through a middle order use exact arithmetic. An independent phase per order gives a second family of transfers that still composes. Flipping the sign of just one observer preserves both diagonal lengths and reverses a nonzero mixed pairing. These checks supply no Lean evidence.

## What remains

This identifies a single shared signed line by its readings. It does not justify identifying two full midpoint families or carrying every finite mode into a limiting spectrum. The next comparison is to test one candidate on a sum of distinct shared modes and on the remaining perpendicular family. A common dense domain, analytic self-adjointness, discreteness and independent arithmetic identification with all multiplicities remain open.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-scale/replay.txt) compiled 331 sources. All 35 explicit local declarations reported no axioms. The general proof checked 4,101 declarations including 3,339 theorems without native naturals or the field model. The full replay checked 7,353 declarations in an empty kernel and recorded 5,780 theorem statements. It checked all three input domains against the locked selection and rejected a corrupted public proof.

The guard discarded three objects after incomplete memory readings and rebuilt them successfully. Peak recorded child RSS was 1,037.2 MiB under the 9,536 MiB limit. The [saved inventory](../verification/hp-scale/summary.json), 37 package tests and four coordinate tests passed. The [premise audit](PREMISES.md#dependency-audit) covers the inherited foundation and the generated helper.

Run from the RH copy with the [prepared compiler and archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-scale/check_scale.py --build HBReturn.lean
python3 -B hp-scale/check_scale.py --replay
python3 -B hp-scale/check_scale.py --inventory
python3 -B hp-scale/test_scale.py
python3 -B hp-scale/test_coordinates.py
```
