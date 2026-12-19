# What one prime contributes when it repeats

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Public theorem](HXReturn.lean#L32)

At $1+i$ both signed components together recover the unit observation. The same signs occur again at every odd power. Do they still recover it?

**At repetition count $a$, the two signs together carry $1/a$ of the unit mass.** Each carries $1/(2a)$. The square left over is $(a-1)/a$. This holds at **every** zero of the finite trace of a prime power, including any new zeros. The original pair accounts for the whole observation only at the first power.

The proof also recovers a signed lift at every aligned finite trace zero, including orders with different primes. The formula for the mass uses repetition of one prime. The [mixed example](test_coordinates.py) shows why that distinction matters.

## What forces the count

The [two shifts](../hp-coefficient/HVArithmetic.lean#L68) already give a linear coefficient $t$ at coinciding shifts. The [position projection](../hp-weight/HWFirst.lean#L44) gives $ts=v$ at a zero, where $v$ is the terminal position of the second column and $s$ is the mass of the projection. The only new arithmetic question is whether the comparison between $t$ and $v$ knows how many times the prime occurred.

[It does](HXPower.lean#L20), even **away from a zero**. Every walk to an associate of $p^a$ satisfies $t=av$ for every aligned shift $z$. The power and count are the recovered relations `rpow_at` and `rc_count`. The proof works at count zero and never divides by a position. The [last step](HXStrip.lean#L53) uses the prime divisor comparison to recover the norm $n$ of $p$ at each step, even if the actual prime names vary.

Here is the calculation in column notation. Each equality of measured values means agreement of rows. The [old step](../hp-coefficient/HVStep.lean#L34) sends

$$
(u,h)\longmapsto(x,j),\qquad j=h+zu,\qquad x=nu+j.
$$

Write $A$ for this update, $B$ for the two current columns $(u,h),(v,g)$, and $D$ for their changes. The changed column gains the [old position in both entries](HXSource.lean#L34). Write $E(u,h)=(u,u)$ for this contribution. Then the updates read $B'=AB$ and $D'=AD+EB$. These letters abbreviate the existing row comparisons. Lean uses the relations on the columns throughout.

1. Write $y$ for the second position after the step. The simultaneous [column comparison](HXTurn.lean#L18) propagates $h=zv$ and $y=u+v$. Thus $\operatorname{tr}(EB)=y$. [One more step](HXSource.lean#L18) gives $\operatorname{tr}(AEB)=x+y$, the next second position.
2. [Track two readings](HXAdvance.lean#L21) at the same time. At count $a$ they are $\operatorname{tr}(D)=av$ and $\operatorname{tr}(AD)=ay$. The latter applies the ordinary step to the changes, with no further source. Initially both readings are blank.
3. [Eliminating the lower entry](HXScale.lean#L52) shows that the positions of the second column and the [diagonal sums](../hp-prime/HJEliminate.lean#L45) of the stepped changes satisfy the same three-term relation $b_{j+2}+n b_j=(1+n+z)b_{j+1}$. Therefore $\operatorname{tr}(A^2D)=a(x+y)$. This uses cancellation of a common summand.
4. [Add the two source readings](HXAdvance.lean#L46). Now $\operatorname{tr}(D')=(a+1)y$ and $\operatorname{tr}(AD')=(a+1)(x+y)$. This proves the two claims together.

## Why the signs exist

Take any aligned shift whose finite trace vanishes. The [previous comparison](../hp-weight/HWRoot.lean#L61) constructs a trial returning on the doubled order. [Test that trial against itself](HXLift.lean#L19). If $m$ is the positive mass of its input and $b$ is the square of its response, then

$$
b+zm=0 .
$$

The recovered quotient rule makes $-z=b/m$ a real square. It supplies a self-conjugate $h$, and the turn supplies $d=ih$ with $d^2=z$. Returning to the original trace at this $d$ gives zero. Conversely the same returned trial recovers the arithmetic reading. No square root of the shift is added to the datum. This argument recovers a square root **of a shift already present**. It gives no general splitting theorem for trace polynomials.

## Why the mass is exact

At the same returned trial the slope comparison makes $v$ and $t$ live. [Combine](HXCompare.lean#L30) the independent equality $t=av$ with the projection equality $ts=v$. [Cancellation](HXMass.lean#L30) gives $as=1$ and determines $s$ uniquely by row. If $r$ denotes either signed mass and $g$ the remaining square, then

$$
r+r=s,\qquad s+g=1,\qquad (a+a)r=1,\qquad ag+1=a.
$$

[Both signs](HXComponents.lean#L30) use the very same unit, graph and first slot. Every representative of either signed mode has the stated mass. Their projections sum to the position projection against every valid test. The gap vanishes precisely when this projection agrees with the unit on the tested rows, equivalently when $a$ agrees with the unit. The [visible realization](HXVisible.lean#L31) keeps the order, the paired action and the returned trial together.

At two steps of distinct norms $n_1,n_2$, the coordinate test gives $t-2v=n_1-n_2$. The equal-weight conclusion cannot be extended just by counting steps of a mixed order.

## Seven repetitions

[The witness](HXSeventh.lean#L42) starts with $p=1+i$, norm two, one-step zero $z=-3$ and both signs over that square. The [odd-power theorem](../hp-prime/HJParity.lean#L50) gives the seventh return. The recovered unit supplies $2,3,6,7,14$ by addition. The proof constructs a common trial and checks $7s=1$, $14r=1$ and $7g=6$, with $g$ strictly positive. The [closed model](HXReturn.lean#L89) recovers the input and instantiates the same theorem.

The [independent coordinate check](test_coordinates.py) works modulo the entire seventh trace polynomial, with $x=z+3$. It checks the mass and supplies an inverse of the coefficient modulo the trace. Adding the position projections by the trace of multiplication in this quotient recovers the unit at every position. Removing the contribution at $x=0$ leaves exactly the computed residual. This calculation and the [cubic obstruction over a quadratic tower](../hp-weight/SEVENTH.md) are outside the Lean proof.

## Next comparison

The first missing implication is recovery of the residual from **other** components on the same observed space. For a family of distinct visible signed components, does adding their columns against every test produce a column in that space? If it does, orthogonality and the individual weights suggest a sharp test. A sum of $k$ components should give the unit exactly when $k=2a$. Proving the existence of enough components may require extending the scalar domain while preserving every old comparison. An order with fewer distinct signed values and a nonzero gap would refute unconditional recovery on that domain.

A shared value on two different orders already carries different weights when the exponents differ. A common operator must account for that change of observation. The finite results do not construct a Hilbert completion, establish a densely defined self-adjoint operator there, or identify its full spectrum and multiplicities with the nontrivial zeta zeros.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-repetition/replay.txt) compiled all 285 sources. The 34 local declarations reported no axioms. The general proof replayed 4,001 declarations and 3,262 theorems without native natural numbers or the field model. The full replay checked 7,253 declarations and recorded 5,703 theorem statements in an empty kernel. It verified all three binder domains and rejected a corrupted public proof. Three missing final memory readings led to discarded objects and successful guarded retries. The peak recorded child RSS was 992.8 MiB against a limit of 9,536 MiB.

Run from the RH copy with the [prepared compiler and proof archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-repetition/check_repetition.py --build HXReturn.lean
python3 -B hp-repetition/check_repetition.py --replay
python3 -B hp-repetition/check_repetition.py --inventory
python3 -B hp-repetition/test_repetition.py
python3 -B hp-repetition/test_coordinates.py
```

All 36 package tests and three exact coordinate checks passed. The [checker](check_repetition.py) and [controls](test_repetition.py) separate the arithmetic identity, the lift and the measurement. See the [dependency audit](PREMISES.md#dependency-audit) for suppliers, inherited rules and the verification boundary.
