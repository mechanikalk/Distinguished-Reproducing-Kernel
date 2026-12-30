# What one midpoint measures in the two signs

[Public theorem](HWReturn.lean#L30) · [Premise audit](PREMISES.md) · [Hilbert–Pólya plan](../hilbert-polya/README.md)

**A midpoint observation splits the mass associated with a finite trace zero equally between its two signs.** The two projected components add back to the position component against every allowed test. This is stronger than an equality of masses.

Fix a nonempty prime order. Let $z=d^2$ be a zero of its trace, $v$ its second column's position and $t$ its linear trace coefficient in $z$. Equalities of measured quantities mean agreement of comparison rows. Let $N$ be the unit observation at the join between the two copies of the order.

Write $s$ for the squared length of the component of $N$ along the returning position table alone. The [first comparison](HWZero.lean#L44) constructs that component and proves

$$
t s=v,\qquad 0<s\leq 1.
$$

The equation determines $s$ even before choosing a square root of $z$. Whenever $d=ih$ with $h$ aligned, the [signed comparison](HWSigns.lean#L59) supplies two distinct, opposite eigenvalues on the same observed family. Their weights are

$$
w_+=w_-=\frac{s}{2}=\frac{v}{2t}.
$$

The statement in Lean uses addition and multiplication. Each proposed weight $w$ occurs exactly when $w+w=s$. The signed values are in the original $h$ normalization. The corresponding ordinates are $h/2$ and $-h/2$.

## What selects a component

The [earlier observation](../hp-midpoint/HMProbe.lean#L26) reads a position at the join. How much of it can be accounted for by one eigenstate $U$? Keep the original pairing, linear in its first argument. A candidate $B$ has to pass [two tests](HWPart.lean#L21) for a single scalar $a$.

$$
\langle B,Y\rangle=a\langle U,Y\rangle\quad\text{for every valid }Y,\qquad
\langle B,U\rangle=\langle N,U\rangle .
$$

The first test follows one direction. The second requires the remainder to vanish against that direction. These tests use no trace, eigenvalue or prescribed mass. For a state of live mass, [solve for the scale](HWPart.lean#L30) and apply it to both slots. [Every passing candidate](HWPart.lean#L58) agrees by weighted rows. The weight is defined to be the self-pairing of such a component.

Testing the first equation at $N$ and $B$ and reversing the second shows that
$\langle B,B\rangle=\langle B,N\rangle$. [This mass is positive](HWMeasure.lean#L27) for a live observation. [Changing the eigenstate](HWExchange.lean#L36) at the same eigenvalue preserves the component itself. At different eigenvalues [components are orthogonal](HWExchange.lean#L65).

## Where the factor of two enters

The [previous calculation](../hp-coefficient/README.md) gave $t v^*=m$, where $m=\langle\Phi,\Phi\rangle$ is the mass of the position table. It supplied an eigenpair on the same graph. The [new lift](HWTrial.lean#L26) retains the actual positions $\Phi$ and responses $\mathrm{P}$ of the returning trial. Its eigenstate has the form $U=(\Phi,k\mathrm{P})$.

Test the eigenvalue law separately against the first and second slots by putting a blank in the other slot. If their masses are $m_1,m_2$, the two mixed readings are $h m_1$ and $h m_2$. The forward and reverse comparisons identify them up to adjoint. Each is self-adjoint, and $h$ is live. Hence [the slot masses agree](HWBalance.lean#L21). This argument works on the original paired relation, independently of the arithmetic walk.

For the position alone, the pairing with $N$ reads $v$ and the mass is $m$. For the entire signed state the same pairing reads $v$ and the mass is $2m$. The [component rule](HWMeasure.lean#L53) says that if $c v^*$ is the state's mass, the weight $w$ satisfies $c w=v$. Applying it first with $c=t$, then with $c=2t$, gives [the split](HWShare.lean#L38). The [gap](HWGap.lean#L17) is a recovered real square $1-s$. It vanishes precisely when the position component agrees with $N$.

## Recombining the observations

The two lifts have the very same positions. Against a test in the response slot the eigenvalue relations give $h y_+=-h y_-$. The [response readings cancel](HWCancel.lean#L22) because $h$ is live. The common midpoint fixes the two projection scales, each half the scale of the position projection.

Consequently, for any allowed representatives $B_+, B_-$ and the position component $D$, the [full comparison](HWCombine.lean#L44) gives

$$
\langle B_+,Y\rangle+\langle B_-,Y\rangle=\langle D,Y\rangle
$$

for every valid $Y$. This makes sense using the old comparison columns even before constructing an addition operation on a space of states. At the [closed example](HWExample.lean#L40) $p=1+i$, $z=-3$ and $t=v=1$. The two weights are each $1/2$ and $D$ agrees with $N$.

## Changing the order

The [independent coordinate tests](test_coordinates.py) check complex rescalings of the two slots and odd repetitions of a prime. They also compare the two orders of $p=1+i$ and $q=2+i$. Both have trace $z^2+9z+11$. At $z=(-9+\sqrt{37})/2$ and $z=(-9-\sqrt{37})/2$, respectively, the total weights of the sign pairs are

| Order | First zero | Second zero |
| --- | ---: | ---: |
| $p,q$ | $1/2+3/(2\sqrt{37})$ | $1/2-3/(2\sqrt{37})$ |
| $q,p$ | $1/2-3/(2\sqrt{37})$ | $1/2+3/(2\sqrt{37})$ |

The four projected states reconstruct the midpoint and the first five iterates of the squared action exactly in both orders. The table is a calculation in rational coordinates extended by $\sqrt{37}$. It suggests that a comparison across orders preserving the trace can still move the unit observation. These tests supply no proof data to Lean.

## Next comparison

Can the unit observation be recovered from all the signed components on one order? The [seventh power of the norm-two prime](SEVENTH.md) exposes a scalar obstruction. The old pair accounts for $1/7$ of the mass. Every further trace zero needs a root of an irreducible cubic, which is absent in a tower of quadratic extensions of the rationals. This coordinate argument makes it important to identify the completion and prove it preserves the old observations. The two-order calculation also asks which changes of the cut preserve the action while moving the probe.

These are finite results. The [extra finite zero](../zeta-axis/IDENTIFICATION.md#L72) rules out simply collecting the finite spectra in the ordinary complex interpretation. The common Hilbert space, dense domain, full self-adjointness, discreteness and independent identification with the nontrivial zeta zeros and their multiplicities remain open.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-weight/replay.txt) compiled 272 sources and all 37 local declarations reported no axioms. The independent general replay checked 3,191 theorems in 3,922 declarations without native natural numbers or the field model. Including the closed example, the empty kernel replayed 7,174 declarations and checked 5,632 theorem statements. It compared all three input domains with `polar_select` and rejected a corrupted proof of `hw_return`.

The [inventory](../verification/hp-weight/summary.json), 37 [audit tests](test_weight.py) and four [coordinate tests](test_coordinates.py) passed. From the RH copy use the [prepared compiler and archive](../polarization/README.md#verification). The [checker](check_weight.py) requires the shared exclusive lock and uses a single worker with allocation and resident memory limits of 9,536 MiB. Peak child RSS was 1,020.6 MiB. The guard stopped three compiles after writing their objects and losing an exit reading. The checker discarded those objects and rebuilt them under the guard. The kernel audit ran once.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-weight/check_weight.py --build HWReturn.lean
python3 -B hp-weight/check_weight.py --replay
python3 -B hp-weight/check_weight.py --inventory
python3 -B hp-weight/test_weight.py
python3 -B hp-weight/test_coordinates.py
```
