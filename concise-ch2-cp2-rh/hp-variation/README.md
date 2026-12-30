# A first variation on the measured graph

[Hilbert–Pólya research plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Public theorem](HRReturn.lean#L33)

**At a zero of the finite prime trace, one nonzero change at the join returns the position to first order.** The change is unique by rows. If $x$ is the old midpoint, $\Phi$ the input positions on the two copies and $t$ that change, the [equation](HRSlope.lean#L40) is

$$
t\,x^*=\langle\Phi,\Phi\rangle,\qquad
\langle\Phi,\Phi\rangle>0.
$$

Both sides are measured on the same graph. The old trial has to pass both boundary tests. For the change we only ask for the final position to return. Even with this freedom a blank change is impossible.

## What changes

Fix a nonempty order of covers with endpoint $q$. Each cell has its old label $p$. Denote the incoming position and boundary reading by $(x,h)$ and the outgoing pair by $(y,j)$. At squared shift $z=d^2$ the cell equations in scalar notation are

$$
p j=h+zx,\qquad y=p^*x+j .
$$

The [old experiment](../hp-source/README.md) starts at $(0,q)$, runs two copies and subtracts $c$ from the boundary reading at the join. The final pair must be $(0,-q^*)$. Only the trace row $c=\tau(z)$ passes. [Keeping the actual tables](HRLink.lean#L28) gives precisely that experiment.

In the first equation the coefficient of a unit change of $z$ acting on $x$ is $x$. This suggests testing the same graph with the original input positions as a source. In dots for the new readings the equations are

$$
p\dot j=\dot h+z\dot x+x,\qquad
\dot y=p^*\dot x+\dot j .
$$

Fixing the initial data gives $(0,0)$ for the new initial pair. Subtract $t$ at the join and ask for $\dot y_{\mathrm{end}}=0$. The [definition](HRRun.lean#L55) uses just the driven run and the final position. [One cell](HRCell.lean#L19) admits every aligned source, and [joining](HRJoin.lean#L50) retains that property. [Construction by covers](HRBuild.lean#L22) supplies the graph before choosing any shift or source.

These are first-order equations in the squared shift. The proof establishes the return law for those equations. The [next proof](../hp-coefficient/README.md) identifies the answer with the linear coefficient of the independently defined arithmetic trace.

## Two shifts

Let $\Phi,R$ be the positions and responses at $z$, and $\Psi,\Omega$ those at $s$. Write $c,c'$ for the accepted readings and $x,x'$ for their midpoints. Test each trial against the other. Both outer positions vanish. At the common position the outgoing and incoming boundary terms leave exactly the jump. [Reversing](HRPairing.lean#L39) the second test gives the [two equalities](HRMixed.lean#L29)

$$
\begin{aligned}
c(x')^*&=\langleR,\Omega\rangle+z\langle\Phi,\Psi\rangle,\\
x(c')^*&=\langleR,\Omega\rangle+s^*\langle\Phi,\Psi\rangle .
\end{aligned}
$$

Thus $\tau(z)v(s)^*-v(z)\tau(s)^*=(z-s^*)\langle\Phi,\Psi\rangle$ where $v$ denotes the midpoint column. The column comparison uses the same order. No division by $v$ is needed.

Taking the same trial twice at $c=0$ forces $z=z^*$. The [mass is positive](HRLink.lean#L65) because vanishing of every measured position would force a blank midpoint. On the first half the response would then vanish by the self-test, contradicting the live input $q$ in a test at the unit.

## Why the change is forced

At $z=z^*$ test the changed trial against the old trial and reverse the tests. Write $j$ for the old final reading. The [comparison](HRCompare.lean#L42) keeps the final term

$$
t x^*=\dot x_{\mathrm{mid}}c^*+\dot y_{\mathrm{end}}j^*
       +\langle\Phi,\Phi\rangle .
$$

At a trace zero the first term disappears. Since $j=-q^*$ is live, the [return condition](HRCompare.lean#L65) is equivalent to the displayed mass law at the top. The earlier [midpoint argument](../incidence-line/RHWeakColumns.lean#L119) excludes $x=0$ at a zero. We can therefore [solve for the change](HRScalar.lean#L34) and [realize it](HRSlope.lean#L96) with the same graph. Its mass excludes the blank row.

More generally, take any aligned source $\Delta$. Its [unique jump](HRSlope.lean#L61) satisfies $t x^*=\langle\Delta,\Phi\rangle$. Consequently the sources that return the position with zero jump are **exactly those orthogonal to $\Phi$**. Taking $\Delta=\Phi$ gives the nonvanishing result.

There is still a choice of trial. Take two accepted trials on that graph with the same midpoint by rows. Testing the change of the first against the second shows the cross pairing equals the first mass. Interchanging the trials gives the second mass. Reversal and reality of the first mass give [the same mass and change](HRSlope.lean#L116) for both. [Every such midpoint](HRLink.lean#L43) agrees with the same column.

## Scope and checks

[The endpoint equivalence](HREndpoint.lean#L47) quantifies over orders on both sides. At a given endpoint different orders can give different trace values. The empty order cannot contribute a zero. The [closed witness](HRReturn.lean#L71) includes $p=1+i$, $h^2=3$, $d=ih$, $z=-3$, an actual trace zero and a permitted nonblank change.

[Independent coordinate tests](test_coordinates.py) expand trace coefficients by summing closed paths, then compare the resulting linear coefficient with two driven trials. They cover 120 words and 19 real shifts each, with 12 zeros and 51 blank midpoints. The earlier [two-shift tests](../hp-source/test_source.py) include complex shifts. Neither computation supplies anything to Lean.

| Coordinate example | Trace | Midpoint | Change for both readings | Diagnostic |
| --- | ---: | ---: | ---: | --- |
| $p=1+i$, $z=-3$ | 0 | 1 | 1 | Reversing the source changes the sign of the answer. |
| $p^2$, $z=-1$ | 0 | 2 | 4 | The outgoing reading accepts every change. |
| $p^2$, $z=-3$ | −4 | 0 | 0 | The position accepts every change. |

## Next comparison

Mark one cell on both traversals. Keep its two old inputs as the source and blank the rest. The measured pairing is now the sum of the two local squares. In the 12 coordinate zeros above, the required jump also equals the midpoint $v_k$ of the original order cut just before the marked cell $k$. That jump returns **both** changed boundary readings. The observed formula is

$$
v_k v^*=|\Phi_{\mathrm{left},k}|^2+|\Phi_{\mathrm{right},k}|^2.
$$

Can this equality be derived by moving the initial cut on the same recovered graph? Adding the contributions would then relate the jump to the sum of the rotated positions. The [two-shift recursion](../hp-coefficient/HVArithmetic.lean#L76) already identifies the total jump independently. Its decomposition into rotated positions remains open in Lean.

The [extra zero in the union of orders](../zeta-axis/IDENTIFICATION.md#L72) still has to be accounted for. A common Hilbert space, dense domain, self-adjointness there, discreteness and exact identification with the nontrivial zeta zeros including multiplicities remain open.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-variation/replay.txt) compiled 239 sources. All 53 local declarations reported no axioms. The general proof checked 3,135 theorems in 3,847 declarations without native natural numbers or the field model. With the closed example the empty kernel replayed 7,099 declarations and checked 5,576 theorem statements. The checker verified the three input domains against `polar_select` and rejected a corrupted proof.

The [inventory](../verification/hp-variation/summary.json), all 37 [audit tests](test_variation.py) and four [coordinate tests](test_coordinates.py) passed. Run from the RH copy with the [prepared compiler and archive](../polarization/README.md#verification). The [checker](check_variation.py) uses the shared exclusive lock, one Lean process and 9,536 MiB allocation and resident memory limits. Peak child RSS was 1,012.7 MiB. The guard stopped two source compiles after an object write and a lost exit reading. Both outputs were discarded and rebuilt. The kernel audit ran once.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-variation/check_variation.py --build HRReturn.lean
python3 -B hp-variation/check_variation.py --replay
python3 -B hp-variation/check_variation.py --inventory
python3 -B hp-variation/test_variation.py
python3 -B hp-variation/test_coordinates.py
```
