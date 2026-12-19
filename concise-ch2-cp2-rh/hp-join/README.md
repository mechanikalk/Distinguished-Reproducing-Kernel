# What survives a shared vertex?

[Hilbert–Pólya plan](../hilbert-polya/README.md#the-hilbert–pólya-goal) · [Premise audit](PREMISES.md) · [Research list](../RESEARCH-TOPICS.md)

The [repeated edge](../hp-observable/README.md) has a total action on the two families seen by its original comparisons. What happens to that action when the right end of one piece is the left end of the next? Closing the pieces separately would set their common value to zero. The old [weak comparison](HKWord.lean#L29) lets it vary, including in the tests.

[The public theorem](HKReturn.lean#L31) starts at the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). For every allowed unit and turn and every nonempty finite order of Gaussian covers, it constructs a graph for the order followed by itself. The same graph works at every displacement admitting a square. On the space seen by that graph, the paired action has an output at every input. The output is unique by comparison rows and the action equals its full algebraic adjoint there.

The theorem then compares eigenstates with the old trace. **Visibility matters.** Require the weighted first slot to lie on the scalar axis at every tested position and to be live at the join between the two copies. For $d=ih$, existence of such an eigenstate at $h$ is equivalent to a zero diagonal sum for that order. Allowing all orders at the endpoint gives exactly the original finite trace zero test. Reality and centering of an eigenvalue hold even without visibility.

## How the action is supplied

At one edge the [old discrepancy](HKCell.lean#L32) is $\rho=y-p^*x$. Keep both endpoints free. The [join](HKJoin.lean#L34) uses one common value for the adjacent endpoints. A test has its own common value. The [sum construction](HKIndex.lean#L118) keeps each occurrence on each side and splits every reading into its two original totals. It also combines any two tables by [evaluation](HKJoin.lean#L42).

Two comparisons survive each join.

1. [Fill the input](HKFill.lean#L34) from its weighted entries, with the prescribed first and final values. Once the outer ends are blank, a test supported on the first position forces that weighted entry to be blank. Conversely, every such input occurs by rows in a trial. [Its discrepancies supply its forward partner](HKInput.lean#L48). This proves exactly which weighted inputs are seen. The midpoint is free.
2. [Run a response test backwards](HKReverse.lean#L25). Write $B$ for the test, $\phi$ for the input and $\chi$ for a reverse table with first entry $v$. The proof supplies boundary coefficients $r,k$ so that for every trial from $x$ to $y$,

$$
 \langle B,\rho\rangle+[r+v,x]=\langle\chi,\phi\rangle+[k,y].
$$

At a shared vertex [choose](HKReverse.lean#L81) $r_2+v_2=k_1$. The common contribution cancels for every value there. At blank outer ends take $v=0$. The [resulting reverse table](HKReverse.lean#L107) is itself a seen input. These two partner conditions are [necessary and sufficient for totality](HKSelf.lean#L21). Both are [proved](HKReady.lean#L58) for the joined relation. This does not classify every seen response as an actual discrepancy table.

## Why the output is forced

For two proposed outputs $V,Y$, the [plane comparison summed over both slots](HKRead.lean#L121) gives a real square

$$
 \langle V,V\rangle+\langle Y,Y\rangle-\langle V,Y\rangle-\langle Y,V\rangle .
$$

It vanishes exactly when the two weighted tables agree by rows in both slots at every tested position. If each output can serve as the next input, [the two resulting tests](HKDomain.lean#L27) force this square to vanish. Totality supplies both continuations. The same argument [compares two adjoint candidates](HKSelf.lean#L49). Every output already passes the adjoint test by symmetry. A candidate passing every test therefore agrees by rows with the supplied output, and [replacement](HKDomain.lean#L47) proves it is an output too.

This is [adjoint equality](HKSelf.lean#L71) on [the observed space](../hp-observable/HOVisible.lean#L32). It concerns the weighted entries, with no assertion of equality of the names of points, the two weights separately or entries outside the measured positions.

## Comparing the independent readings

The [construction](HKExact.lean#L70) uses no eigenvalue, trace zero or critical-line result. The [family certificate](HKExact.lean#L39) matches the midpoint and the full range of test readings for scalar trials at every displacement with a square. The tests can range over the entire plane. Different presentations of a trial can yield the same readings.

- [The eigenpair test](HKEigen.lean#L31) uses just the action, a live state and pairings on the observed space. Testing against the input and output forces the output to agree with the scaled input by rows. This [extends the comparison](HKEigen.lean#L71) to ambient tests. Every such value is real. The [centered ordinate](HKExample.lean#L32) $\lambda$ satisfying $2\lambda=h$ is unique by rows and gives $s=\tfrac12+i\lambda$ with $s+s^*=1$.
- [Visibility](HKRecover.lean#L34) concerns the weighted first slot alone. Filling that input and using uniqueness recovers the actual response. The [stationary comparison](HKMode.lean#L61) and the previous lift and recovery now work in both directions, giving [the exact criterion](HKExact.lean#L48) at each scalar $h$.
- The earlier columns exist for every such order. [Every representation by those columns](HKTrace.lean#L41) gives the same zero test. [Forgetting the order on both sides](HKTrace.lean#L54) gives $\mathrm{HKEndpoint}(q,h)\iff\mathrm{ProbeTrace}(ih,q,0)$. This is an equivalence of zero tests. It supplies neither trace magnitudes nor orders of vanishing.

## The prime, square and cube

The [closed model](HKReturn.lean#L96) realizes $p=1+i$, $pp^*=2$ and both signs $h^2=3$. At $p$ the two visible states are orthogonal on one graph. At $p^3$ both occur on one graph there too. At $p^2$ neither sign occurs visibly in any order. More generally, [at every value already seen at a prime](HKTrace.lean#L73), the same visible value occurs at a power exactly when its exponent is odd.

The [coordinate controls](test_join.py) help explain the exclusion. With blank endpoints, the first slots $(0,1)$, $(0,1,0,i)$ and $(0,1,0,i,0,-1)$ all solve the forward then reverse comparison at squared value $3$. Their midpoints are $1,0,i$. The four-edge trial is stationary even though the midpoint misses it. The controls also compare joining before and after closing the pieces. These calculations supply no premises to Lean.

## Why the endpoint comparison ranges over orders

The earlier [four-step calculation](../DIAMOND.md#L86) raises a sharper question. Can a permutation change whether a reading is **zero**? In the [coordinate test](test_join.py#L85) take $p=1+i$, $q=2+i$, $r=3+2i$ and $h^2=7$. Both orders have the same product. Initialize the trial at zero and one. Write $Y_j$ for its entry with the product of the intervening edge factors cleared.

| Order | Norms | Midpoint $Y_4$ | Final $Y_8$ | Trace |
| --- | --- | ---: | ---: | ---: |
| $p,q,r,q$ | $2,5,13,5$ | $25$ | $0$ | $0$ |
| $p,q,q,r$ | $2,5,5,13$ | $-23$ | $-3864$ | $168$ |

The test computes the two columns and the interior trial by separate recurrences, then checks the forward and reverse discrepancies directly. In the second order the last equation fails. The [larger check](test_join.py#L74) compares 2,280 cases with the [double traversal identity](../incidence-line/RHWeakDouble.lean#L45), preserving the midpoint factor even when it is zero. These are numerical controls. The general Lean theorem quantifies over orders and supplies no rule choosing one of them.

## Next implication

Can the original midpoint comparison itself select the space on which it sees every mode? Test an input at the midpoint, then test its successive outputs at that same place. Determine which directions all these readings miss, and whether the remaining directions force the scalar condition used above. A live eigenstate missed at every step would refute unrestricted visibility. A proposed restriction must be justified by the original comparisons and tested across different orders and refinements.

There is one construction per order. A common space, its completion, a densely defined self-adjoint operator, discreteness and an independent identification of the Riemann zeros with multiplicities all remain open. The [extra finite zero](../zeta-axis/IDENTIFICATION.md#L72) already rules out simply collecting the finite answers.

## Verification

**2026-12-19** · [Fresh guarded replay](../verification/hp-join/replay.txt) compiled 167 sources. All 102 new declarations reported no axioms. The general proof replayed 3,055 theorems in 3,709 declarations without native natural numbers or the field model. The full replay checked 5,496 theorem statements in 6,961 declarations. It matched the three binder domains of `polar_select` and rejected a corrupted proof. One predecessor object was discarded and rebuilt after a lost memory reading at exit. Peak child RSS was 1,000.7 MiB.

The [inventory](../verification/hp-join/summary.json) retains the original 82 host declarations, 14 project primitives and 13 additional generated recursors for the general proof. The [dependency audit](PREMISES.md#dependencies-and-their-removal) accounts for every declaration in that proof. The 36 [package tests](test_join.py) include controls for changes to the input, missing comparisons, new dependencies and early closure of the join.

Run from the RH copy using the [prepared compiler and proof archive](../polarization/README.md#verification). The [checker](check_join.py) waits for the shared guard. One Lean worker runs with both allocation and RSS capped at 9,536 MiB.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-join/check_join.py --build HKReturn.lean
python3 -B hp-join/check_join.py --replay
python3 -B hp-join/check_join.py --inventory
python3 -B hp-join/test_join.py
```
